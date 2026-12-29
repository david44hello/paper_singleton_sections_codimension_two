-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.MatchStep7d_TruncBound
public import SingletonRect.MatchStep3_PositivePairing

/-!
# Proposition 2.1 Step 8: Gaussian Band Kernel Bounds, GWZ Bad-Direction Estimate `(2.6)`, and Continuity/Vanishing

Proves the companion singleton-rectangle paper §2 ("Large line integrals give dense shadings" & "Continuity and vanishing")
using the dyadic Gaussian difference filter `hBand ν t x := gMoll ν (t / 2) x - gMoll ν t x` and
the direction-separated Guth–Wang–Zahl theorem (`MatchStep4_GWZSep.gwz_dir_separated`):
1. Pointwise bounds for `hBand (ν_h) t` (`0 ≤ h ≤ M_tr`, `supp(h) ⊆ closedBall 0 R₀`):
   - `|hBand| ≤ M_tr`,
   - `(18 * M_tr / t)`-Lipschitz,
   - exponential tail outside `closedBall 0 (2 * R₀)`: `|hBand x| ≤ C_R0 * M_tr * t * exp(-‖x‖² / 16)`.
2. Pointwise-in-`h` GWZ bad-direction measure bound (`volume_badDir_le`):
   via maximal `(5 δ)`-direction-separated finite packing + `line_integral_dense_level_set` +
   `gradient_thickening_lower` + `gwz_dir_separated hGWZ (γ / 4)`.
3. Averaged tail estimate **`(2.6)`** (`gwz_tail_estimate_26`) and uniform convergence /
   singleton vanishing of the projected density `(projC c)_# (h_M dx)` along `gMoll (ν_{h_M}) (2⁻ᴺ)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical

namespace SingletonRect.MatchHelpers

open KPlane

/-! ### Part 1: Gaussian Band Filter `hBand` — Supremum, Lipschitz, and Exponential Tail Bounds -/

/-- Dyadic Gaussian difference band filter at scale `t > 0` on `E 3`. -/
def hBand (ν : Measure (E 3)) (t : ℝ) (x : E 3) : ℝ :=
  gMoll ν (t / 2) x - gMoll ν t x

/-- Exact `E 3` unit direction of the fiber line of `projC c`: `v(c) = (1 + ‖c‖²)^{-1/2} (1, c₀, c₁)`. -/
def unitDir (c : E 2) : E 3 :=
  (Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ • WithLp.toLp 2 (Fin.cases (1 : ℝ) (fun i : Fin 2 ↦ c i))

/-- Lift `y ∈ E 2` to `(0, y₀, y₁) ∈ E 3`. -/
def liftY (y : E 2) : E 3 :=
  WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun i : Fin 2 ↦ y i))

/-- Base point of the fiber line of `projC c` over `y`, orthogonalized against `unitDir c`. -/
def orthoBase (y c : E 2) : E 3 :=
  liftY y - (inner ℝ (liftY y) (unitDir c)) • unitDir c

/-- Projected fiber density of `f : E 3 → ℝ` under `projC c` at `y ∈ E 2`. -/
def projDens (c : E 2) (f : E 3 → ℝ) (y : E 2) : ℝ :=
  ∫ u : ℝ, f (WithLp.toLp 2 (Fin.cases u (fun i : Fin 2 ↦ y i + c i * u))) ∂volume

/-- Supremum of the fiber `L¹` norm of `f` over all `y ∈ E 2` (defined via `⨆` in `ℝ≥0∞`). -/
def supFiberL1 (c : E 2) (f : E 3 → ℝ) : ℝ≥0∞ :=
  ⨆ y : E 2, ENNReal.ofReal (∫ u : ℝ, |f (WithLp.toLp 2 (Fin.cases u (fun i : Fin 2 ↦ y i + c i * u)))| ∂volume)

lemma norm_unitDir (c : E 2) : ‖unitDir c‖ = 1 := by
  unfold unitDir
  have hpos : 0 < 1 + ‖c‖ ^ 2 := by positivity
  set v3 : E 3 := WithLp.toLp 2 (Fin.cases (1 : ℝ) (fun i : Fin 2 ↦ c i))
  have hsq : ‖v3‖ = Real.sqrt (1 + ‖c‖ ^ 2) := by
    have h1 : ‖v3‖ ^ 2 = 1 + ‖c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      have hv0 : v3 0 = 1 := rfl
      have hv1 : v3 1 = c 0 := rfl
      have hv2 : v3 2 = c 1 := rfl
      rw [hv0, hv1, hv2]; simp [Real.norm_eq_abs]; ring
    rw [← Real.sqrt_sq (norm_nonneg _), h1]
  change ‖(Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ • v3‖ = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hsq,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

lemma inner_orthoBase_unitDir (y c : E 2) : inner ℝ (orthoBase y c) (unitDir c) = 0 := by
  unfold orthoBase
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_unitDir, one_pow, mul_one,
    conj_trivial, sub_self]

lemma norm_orthoBase_add_smul_ge (y c : E 2) (s : ℝ) : |s| ≤ ‖orthoBase y c + s • unitDir c‖ := by
  have hsq : ‖orthoBase y c + s • unitDir c‖ ^ 2 = ‖orthoBase y c‖ ^ 2 + s ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, inner_orthoBase_unitDir, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, norm_unitDir, mul_one, sq_abs]
  exact le_of_sq_le_sq (by rw [sq_abs, hsq]; linarith [sq_nonneg ‖orthoBase y c‖]) (norm_nonneg _)

/-- Bi-Lipschitz lower bound on `c ↦ unitDir c` on `[-b, b]^2`:
`‖c₁ - c₂‖ ≤ 2 * (1 + 2 * b ^ 2) * ‖unitDir c₁ - unitDir c₂‖`. -/
lemma norm_sub_le_of_unitDir {b : ℝ} (hb : 0 ≤ b) {c₁ c₂ : E 2}
    (h₁ : ∀ i : Fin 2, |c₁ i| ≤ b) (h₂ : ∀ i : Fin 2, |c₂ i| ≤ b) :
    ‖c₁ - c₂‖ ≤ 2 * (1 + 2 * b ^ 2) * ‖unitDir c₁ - unitDir c₂‖ := by
  set r₁ : ℝ := Real.sqrt (1 + ‖c₁‖ ^ 2)
  set r₂ : ℝ := Real.sqrt (1 + ‖c₂‖ ^ 2)
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr (by positivity)
  have hsq_le : ∀ {c : E 2}, (∀ i, |c i| ≤ b) → 1 + ‖c‖ ^ 2 ≤ 1 + 2 * b ^ 2 := by
    intro c hc
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ‖c 0‖ ^ 2 ≤ b ^ 2 := by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
    have h1 : ‖c 1‖ ^ 2 ≤ b ^ 2 := by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
    linarith
  have hr₁_le : r₁ ≤ Real.sqrt (1 + 2 * b ^ 2) := Real.sqrt_le_sqrt (hsq_le h₁)
  have hr₂_le : r₂ ≤ Real.sqrt (1 + 2 * b ^ 2) := Real.sqrt_le_sqrt (hsq_le h₂)
  have hu0 : (unitDir c₁ - unitDir c₂) 0 = r₁⁻¹ - r₂⁻¹ := by
    simp [unitDir, r₁, r₂, PiLp.sub_apply, PiLp.smul_apply]
  have hui : ∀ i : Fin 2, (unitDir c₁ - unitDir c₂) i.succ = r₁⁻¹ * c₁ i - r₂⁻¹ * c₂ i := fun i ↦ by
    simp [unitDir, r₁, r₂, PiLp.sub_apply, PiLp.smul_apply]
  -- Algebraic identity: `c₁ i - c₂ i = r₁ * ((unitDir c₁ - unitDir c₂) i.succ) - (r₁ * c₂ i) * ((unitDir c₁ - unitDir c₂) 0)`!
  have hid : ∀ i : Fin 2, c₁ i - c₂ i =
      r₁ * (unitDir c₁ - unitDir c₂) i.succ - r₁ * c₂ i * (unitDir c₁ - unitDir c₂) 0 := fun i ↦ by
    rw [hui i, hu0]; field_simp [hr₁.ne', hr₂.ne']; ring
  -- Split `c₁ - c₂ = r₁ • v_tail - (r₁ * (unitDir c₁ - unitDir c₂) 0) • c₂`:
  let v_tail : E 2 := WithLp.toLp 2 fun i : Fin 2 ↦ (unitDir c₁ - unitDir c₂) i.succ
  have hvec : c₁ - c₂ = r₁ • v_tail - (r₁ * (unitDir c₁ - unitDir c₂) 0) • c₂ := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, v_tail]
    change c₁ i - c₂ i = r₁ * (unitDir c₁ - unitDir c₂) i.succ - r₁ * (unitDir c₁ - unitDir c₂) 0 * c₂ i
    rw [hid i]; ring
  have hv_le : ‖v_tail‖ ≤ ‖unitDir c₁ - unitDir c₂‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    have h0 : 0 ≤ ‖(unitDir c₁ - unitDir c₂) 0‖ ^ 2 := sq_nonneg _
    have h1 : v_tail 0 = (unitDir c₁ - unitDir c₂) 1 := rfl
    have h2 : v_tail 1 = (unitDir c₁ - unitDir c₂) 2 := rfl
    rw [h1, h2]; linarith
  have hv0_le : |(unitDir c₁ - unitDir c₂) 0| ≤ ‖unitDir c₁ - unitDir c₂‖ :=
    PiLp.norm_apply_le (unitDir c₁ - unitDir c₂) 0
  have hc2_le : ‖c₂‖ ≤ r₂ := by
    have : ‖c₂‖ ^ 2 ≤ 1 + ‖c₂‖ ^ 2 := by linarith
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact this) hr₂.le
  rw [hvec]
  calc ‖r₁ • v_tail - (r₁ * (unitDir c₁ - unitDir c₂) 0) • c₂‖
      ≤ ‖r₁ • v_tail‖ + ‖(r₁ * (unitDir c₁ - unitDir c₂) 0) • c₂‖ := norm_sub_le _ _
    _ = r₁ * ‖v_tail‖ + r₁ * |(unitDir c₁ - unitDir c₂) 0| * ‖c₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hr₁.le, Real.norm_eq_abs, abs_mul,
          abs_of_pos hr₁, mul_assoc]
    _ ≤ r₁ * ‖unitDir c₁ - unitDir c₂‖ + r₁ * ‖unitDir c₁ - unitDir c₂‖ * r₂ := by gcongr
    _ = r₁ * (1 + r₂) * ‖unitDir c₁ - unitDir c₂‖ := by ring
    _ ≤ 2 * (1 + 2 * b ^ 2) * ‖unitDir c₁ - unitDir c₂‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1_le : (1 : ℝ) ≤ Real.sqrt (1 + 2 * b ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
        calc r₁ * (1 + r₂)
            ≤ Real.sqrt (1 + 2 * b ^ 2) * (Real.sqrt (1 + 2 * b ^ 2) + Real.sqrt (1 + 2 * b ^ 2)) := by gcongr
          _ = 2 * (Real.sqrt (1 + 2 * b ^ 2)) ^ 2 := by ring
          _ = 2 * (1 + 2 * b ^ 2) := by rw [Real.sq_sqrt (by positivity)]

/-- Supremum bound for `gMoll (volume.withDensity (ofReal ∘ h)) t`: bounded by `M` when `0 ≤ h ≤ M`. -/
lemma gMoll_withDensity_le {h : E 3 → ℝ} (hh_m : Measurable h) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_le : ∀ x, h x ≤ M) (hh_int : Integrable h volume) (x : E 3) :
    gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x ≤ M := by
  unfold gMoll
  have hm' : Measurable (fun w : E 3 ↦ ENNReal.ofReal (h w)) := ENNReal.measurable_ofReal.comp hh_m
  rw [integral_withDensity_eq_integral_toReal_smul hm' (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hgauss_int : Integrable (fun w : E 3 ↦ Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) volume := by
    have h0 : Integrable (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) volume :=
      (integrable_gaussian_E3 (a := 1 / (2 * t ^ 2)) (by positivity)).congr
        (ae_of_all _ fun z ↦ by congr 1; ring)
    have h1 := h0.comp_sub_right x
    exact h1.congr (ae_of_all _ fun w ↦ by dsimp only; rw [norm_sub_rev])
  have hi_lhs : Integrable (fun w : E 3 ↦ (ENNReal.ofReal (h w)).toReal • Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) volume := by
    refine (hgauss_int.const_mul M).mono'
      ((ENNReal.measurable_toReal.comp hm').smul (by fun_prop : Continuous fun w : E 3 ↦
        Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))).measurable).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hh_nn w), Real.norm_of_nonneg (mul_nonneg (hh_nn w) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (hh_le w) (Real.exp_pos _).le
  have hgauss_val : ∫ w : E 3, Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ∂volume =
      (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) := by
    have h1 : (fun w : E 3 ↦ Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) =
        fun w : E 3 ↦ Real.exp (-(1 / (2 * t ^ 2)) * ‖w - x‖ ^ 2) := by
      ext w; rw [norm_sub_rev]; congr 1; ring
    rw [h1, integral_sub_right_eq_self (fun z : E 3 ↦ Real.exp (-(1 / (2 * t ^ 2)) * ‖z‖ ^ 2)) x,
      gaussian_integral_E3 (by positivity)]
    congr 1; field_simp [ht.ne']
  calc (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
        ∫ w : E 3, (ENNReal.ofReal (h w)).toReal • Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ∂volume
      ≤ (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * ∫ w : E 3, M * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) ∂volume := by
        refine mul_le_mul_of_nonneg_left (integral_mono hi_lhs (hgauss_int.const_mul M) fun w ↦ ?_) (by positivity)
        rw [smul_eq_mul, ENNReal.toReal_ofReal (hh_nn w)]
        exact mul_le_mul_of_nonneg_right (hh_le w) (Real.exp_pos _).le
    _ = M * ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2)) := by
        rw [integral_const_mul, hgauss_val]; ring
    _ = M := by
        rw [← Real.rpow_add (by positivity), show -(3 : ℝ) / 2 + 3 / 2 = 0 by ring, Real.rpow_zero, mul_one]

/-- Supremum bound for `hBand`: `|hBand (ν_h) t x| ≤ M`. -/
lemma abs_hBand_le {h : E 3 → ℝ} (hh_m : Measurable h) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_le : ∀ x, h x ≤ M) (hh_int : Integrable h volume) (x : E 3) :
    |hBand (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x| ≤ M := by
  unfold hBand
  have h1 := gMoll_nonneg (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) (show 0 < t / 2 by positivity) x
  have h2 := gMoll_withDensity_le hh_m hM (show 0 < t / 2 by positivity) hh_nn hh_le hh_int x
  have h3 := gMoll_nonneg (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) ht x
  have h4 := gMoll_withDensity_le hh_m hM ht hh_nn hh_le hh_int x
  rw [abs_le]; constructor <;> linarith

/-- Elementary Gaussian gradient bound: for `r ≥ 0`, `r * exp(-r² / 2) ≤ 2 * exp(-r² / 4)`. -/
private lemma mul_exp_neg_sq_div_two_le {r : ℝ} (hr : 0 ≤ r) :
    r * Real.exp (-r ^ 2 / 2) ≤ 2 * Real.exp (-r ^ 2 / 4) := by
  have hsplit : Real.exp (-r ^ 2 / 2) = Real.exp (-r ^ 2 / 4) * Real.exp (-r ^ 2 / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc, mul_comm r, mul_assoc]
  have hr_le : r * Real.exp (-r ^ 2 / 4) ≤ 2 := by
    have hexp : 1 + r ^ 2 / 4 ≤ Real.exp (r ^ 2 / 4) := by linarith [Real.add_one_le_exp (r ^ 2 / 4)]
    have hmul : r ≤ 2 * (1 + r ^ 2 / 4) := by nlinarith [sq_nonneg (r - 2)]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  calc Real.exp (-r ^ 2 / 4) * (r * Real.exp (-r ^ 2 / 4))
      ≤ Real.exp (-r ^ 2 / 4) * 2 := mul_le_mul_of_nonneg_left hr_le (Real.exp_pos _).le
    _ = 2 * Real.exp (-r ^ 2 / 4) := mul_comm _ _

/-- Lipschitz bound for `gMoll (ν_h) t`: `|gMoll (ν_h) t x' - gMoll (ν_h) t x| ≤ (6 * M / t) * ‖x' - x‖`. -/
lemma gMoll_withDensity_lipschitz {h : E 3 → ℝ} (hh_m : Measurable h) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_le : ∀ x, h x ≤ M) (hh_int : Integrable h volume) (x x' : E 3) :
    |gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x' -
      gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x| ≤ (6 * M / t) * ‖x' - x‖ := by
  let ν : Measure (E 3) := volume.withDensity (fun w ↦ ENNReal.ofReal (h w))
  have hm' : Measurable (fun w : E 3 ↦ ENNReal.ofReal (h w)) := ENNReal.measurable_ofReal.comp hh_m
  set v : E 3 := x' - x
  have hgauss_int : ∀ y : E 3, Integrable (fun w : E 3 ↦ Real.exp (-‖y - w‖ ^ 2 / (2 * t ^ 2))) volume := fun y ↦ by
    have h0 : Integrable (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (2 * t ^ 2))) volume :=
      (integrable_gaussian_E3 (a := 1 / (2 * t ^ 2)) (by positivity)).congr
        (ae_of_all _ fun z ↦ by congr 1; ring)
    exact (h0.comp_sub_right y).congr (ae_of_all _ fun w ↦ by dsimp only; rw [norm_sub_rev])
  have hi_w : ∀ y : E 3, Integrable (fun w : E 3 ↦ h w * Real.exp (-‖y - w‖ ^ 2 / (2 * t ^ 2))) volume := fun y ↦
    ((hgauss_int y).const_mul M).mono'
      (hh_m.mul (by fun_prop : Continuous fun w : E 3 ↦ Real.exp (-‖y - w‖ ^ 2 / (2 * t ^ 2))).measurable).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hh_nn w) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_right (hh_le w) (Real.exp_pos _).le)
  have hgm_eq : ∀ y : E 3, gMoll ν t y =
      (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * ∫ w : E 3, h w * Real.exp (-‖y - w‖ ^ 2 / (2 * t ^ 2)) ∂volume := by
    intro y; unfold gMoll; congr 1
    rw [integral_withDensity_eq_integral_toReal_smul hm' (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hh_nn w)])
  -- Pointwise FTC bound on `|exp(-‖x' - w‖² / (2t²)) - exp(-‖x - w‖² / (2t²))|`:
  have hftc : ∀ w : E 3,
      |Real.exp (-‖x' - w‖ ^ 2 / (2 * t ^ 2)) - Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))| ≤
      ∫ s in Icc (0 : ℝ) 1, (2 * ‖v‖ / t) * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2)) ∂volume := by
    intro w
    let φ : ℝ → ℝ := fun s ↦ Real.exp (-‖(x + s • v) - w‖ ^ 2 / (2 * t ^ 2))
    let φ' : ℝ → ℝ := fun s ↦ -(inner ℝ ((x + s • v) - w) v / t ^ 2) * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (2 * t ^ 2))
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := by
      intro s _
      have hlin : HasDerivAt (fun s : ℝ ↦ (x + s • v) - w) v s := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) s := (hasDerivAt_id s).smul_const v
        rw [one_smul] at h1
        simpa using (h1.const_add x).sub_const w
      have hnsq : HasDerivAt (fun s : ℝ ↦ ‖(x + s • v) - w‖ ^ 2) (2 * inner ℝ ((x + s • v) - w) v) s := by
        have h1 : (fun s : ℝ ↦ ‖(x + s • v) - w‖ ^ 2) = fun s ↦ inner ℝ ((x + s • v) - w) ((x + s • v) - w) := by
          ext u; exact (real_inner_self_eq_norm_sq _).symm
        rw [h1]
        have h2 := hlin.inner ℝ hlin
        simpa [real_inner_comm, two_mul] using h2
      have harg : HasDerivAt (fun s : ℝ ↦ -‖(x + s • v) - w‖ ^ 2 / (2 * t ^ 2))
          (-(inner ℝ ((x + s • v) - w) v / t ^ 2)) s := by
        have h1 := hnsq.neg.div_const (2 * t ^ 2)
        convert h1 using 1; field_simp [ht.ne']
      have hexp := harg.exp
      convert hexp using 1
      dsimp only [φ']; ring
    have hint_φ' : IntervalIntegrable φ' volume 0 1 :=
      (by fun_prop : Continuous φ').intervalIntegrable 0 1
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_φ'
    have h01 : φ 1 - φ 0 = Real.exp (-‖x' - w‖ ^ 2 / (2 * t ^ 2)) - Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2)) := by
      simp [φ, v]
    rw [← h01, ← hsub, intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    calc |∫ s in Icc (0 : ℝ) 1, φ' s ∂volume|
        ≤ ∫ s in Icc (0 : ℝ) 1, |φ' s| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ s in Icc (0 : ℝ) 1, (2 * ‖v‖ / t) * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2)) ∂volume := by
          refine setIntegral_mono_on (by fun_prop : Continuous fun s ↦ |φ' s|).continuousOn.integrableOn_Icc
            (by fun_prop : Continuous fun s ↦ (2 * ‖v‖ / t) * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2))).continuousOn.integrableOn_Icc
            measurableSet_Icc fun s _ ↦ ?_
          dsimp [φ']
          rw [abs_mul, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos ht), abs_of_pos (Real.exp_pos _)]
          have hin : |inner ℝ ((x + s • v) - w) v| ≤ ‖(x + s • v) - w‖ * ‖v‖ := abs_real_inner_le_norm _ _
          have hr := mul_exp_neg_sq_div_two_le (r := ‖(x + s • v) - w‖ / t) (by positivity)
          have he1 : -(‖(x + s • v) - w‖ / t) ^ 2 / 2 = -‖(x + s • v) - w‖ ^ 2 / (2 * t ^ 2) := by ring
          have he2 : -(‖(x + s • v) - w‖ / t) ^ 2 / 4 = -‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2) := by ring
          rw [he1, he2] at hr
          calc |inner ℝ ((x + s • v) - w) v| / t ^ 2 * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (2 * t ^ 2))
              ≤ (‖(x + s • v) - w‖ * ‖v‖) / t ^ 2 * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (2 * t ^ 2)) := by gcongr
            _ = (‖v‖ / t) * ((‖(x + s • v) - w‖ / t) * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (2 * t ^ 2))) := by ring
            _ ≤ (‖v‖ / t) * (2 * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2))) := by gcongr
            _ = (2 * ‖v‖ / t) * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2)) := by ring
  -- Integrate `hftc` over `w` via `lintegral_lintegral_swap`!
  have hdiff_le : |gMoll ν t x' - gMoll ν t x| ≤
      (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
        ∫ w : E 3, h w * |Real.exp (-‖x' - w‖ ^ 2 / (2 * t ^ 2)) - Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))| ∂volume := by
    rw [hgm_eq x', hgm_eq x, ← mul_sub, abs_mul, abs_of_pos (by positivity), ← integral_sub (hi_w x') (hi_w x)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∫ w : E 3, (h w * Real.exp (-‖x' - w‖ ^ 2 / (2 * t ^ 2)) -
            h w * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))) ∂volume|
        ≤ ∫ w : E 3, |h w * Real.exp (-‖x' - w‖ ^ 2 / (2 * t ^ 2)) -
            h w * Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))| ∂volume := abs_integral_le_integral_abs
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only; rw [← mul_sub, abs_mul, abs_of_nonneg (hh_nn w)]
  have hbound_enn : ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) *
        ∫ w : E 3, h w * |Real.exp (-‖x' - w‖ ^ 2 / (2 * t ^ 2)) - Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))| ∂volume) ≤
      ENNReal.ofReal ((6 * M / t) * ‖v‖) := by
    have hi_abs : Integrable (fun w : E 3 ↦ h w * |Real.exp (-‖x' - w‖ ^ 2 / (2 * t ^ 2)) -
        Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))|) volume := by
      refine ((hi_w x').sub (hi_w x)).abs.congr (ae_of_all _ fun w ↦ ?_)
      dsimp only [Pi.sub_apply]; rw [← mul_sub, abs_mul, abs_of_nonneg (hh_nn w)]
    rw [ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hi_abs (ae_of_all _ fun w ↦ mul_nonneg (hh_nn w) (abs_nonneg _))]
    have hpt : ∀ w : E 3,
        ENNReal.ofReal (h w * |Real.exp (-‖x' - w‖ ^ 2 / (2 * t ^ 2)) - Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))|) ≤
        ENNReal.ofReal (M * (2 * ‖v‖ / t)) *
          ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2))) ∂volume := by
      intro w
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hi_s : IntegrableOn (fun s : ℝ ↦ M * (2 * ‖v‖ / t) * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2)))
          (Icc (0 : ℝ) 1) volume :=
        (by fun_prop : Continuous fun s : ℝ ↦ M * (2 * ‖v‖ / t) *
          Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2))).continuousOn.integrableOn_Icc
      have hcongr : ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (M * (2 * ‖v‖ / t)) *
            ENNReal.ofReal (Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2))) ∂volume =
          ENNReal.ofReal (∫ s in Icc (0 : ℝ) 1, M * (2 * ‖v‖ / t) *
            Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2)) ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi_s (ae_of_all _ fun _ ↦ by positivity)]
        exact setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ (ENNReal.ofReal_mul (by positivity)).symm
      rw [hcongr]
      apply ENNReal.ofReal_le_ofReal
      calc h w * |Real.exp (-‖x' - w‖ ^ 2 / (2 * t ^ 2)) - Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))|
          ≤ M * ∫ s in Icc (0 : ℝ) 1, (2 * ‖v‖ / t) * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2)) ∂volume :=
            mul_le_mul (hh_le w) (hftc w) (abs_nonneg _) hM
        _ = ∫ s in Icc (0 : ℝ) 1, M * (2 * ‖v‖ / t) * Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2)) ∂volume := by
            rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by ring
    have hm_pair : Measurable (Function.uncurry fun (w : E 3) (s : ℝ) ↦
        ENNReal.ofReal (Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2)))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun p : E 3 × ℝ ↦
        Real.exp (-‖(x + p.2 • v) - p.1‖ ^ 2 / (4 * t ^ 2))).measurable
    have hinner : ∀ s : ℝ, ∫⁻ w : E 3, ENNReal.ofReal (Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2))) ∂volume =
        ENNReal.ofReal ((4 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2)) := by
      intro s
      have hi : Integrable (fun w : E 3 ↦ Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2))) volume := by
        have h0 : Integrable (fun z : E 3 ↦ Real.exp (-‖z‖ ^ 2 / (4 * t ^ 2))) volume :=
          (integrable_gaussian_E3 (a := 1 / (4 * t ^ 2)) (by positivity)).congr
            (ae_of_all _ fun z ↦ by dsimp only; congr 1; ring)
        exact (h0.comp_sub_right (x + s • v)).congr (ae_of_all _ fun w ↦ by dsimp only; rw [norm_sub_rev])
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      have hEq : (fun w : E 3 ↦ Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2))) =
          fun w ↦ Real.exp (-(1 / (4 * t ^ 2)) * ‖w - (x + s • v)‖ ^ 2) := by
        ext w; rw [norm_sub_rev]; congr 1; ring
      rw [hEq, integral_sub_right_eq_self (fun z : E 3 ↦ Real.exp (-(1 / (4 * t ^ 2)) * ‖z‖ ^ 2)) (x + s • v),
        gaussian_integral_E3 (by positivity)]
      congr 1; congr 1; field_simp [ht.ne']
    calc ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2)) *
          ∫⁻ w : E 3, ENNReal.ofReal (h w * |Real.exp (-‖x' - w‖ ^ 2 / (2 * t ^ 2)) -
            Real.exp (-‖x - w‖ ^ 2 / (2 * t ^ 2))|) ∂volume
        ≤ ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2)) *
            ∫⁻ w : E 3, ENNReal.ofReal (M * (2 * ‖v‖ / t)) *
              ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2))) ∂volume ∂volume :=
          mul_le_mul' le_rfl (lintegral_mono hpt)
      _ = ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2)) * ENNReal.ofReal (M * (2 * ‖v‖ / t)) *
            ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ w : E 3, ENNReal.ofReal (Real.exp (-‖(x + s • v) - w‖ ^ 2 / (4 * t ^ 2))) ∂volume ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, lintegral_lintegral_swap hm_pair.aemeasurable]
      _ = ENNReal.ofReal ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2)) * ENNReal.ofReal (M * (2 * ‖v‖ / t)) *
            ENNReal.ofReal ((4 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2)) := by
          simp_rw [hinner]; rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ ENNReal.ofReal ((6 * M / t) * ‖v‖) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hratio : (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (4 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) ≤ 3 := by
            have h4 : (4 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) = 2 ^ ((3 : ℝ) / 2) * (2 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2) := by
              rw [show 4 * Real.pi * t ^ 2 = 2 * (2 * Real.pi * t ^ 2) by ring,
                Real.mul_rpow (by norm_num) (by positivity)]
            rw [h4, mul_left_comm, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi * t ^ 2),
              show -(3 : ℝ) / 2 + 3 / 2 = 0 by ring, Real.rpow_zero, mul_one]
            have h23 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
              have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
              nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((3 : ℝ) / 2)]
            exact h23
          calc (2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (M * (2 * ‖v‖ / t)) * (4 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2)
              = ((2 * Real.pi * t ^ 2) ^ (-(3 : ℝ) / 2) * (4 * Real.pi * t ^ 2) ^ ((3 : ℝ) / 2)) * (2 * M / t * ‖v‖) := by ring
            _ ≤ 3 * (2 * M / t * ‖v‖) := mul_le_mul_of_nonneg_right hratio (by positivity)
            _ = (6 * M / t) * ‖v‖ := by ring
  exact hdiff_le.trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound_enn)

/-- Lipschitz bound for `hBand (ν_h) t`: `|hBand (ν_h) t x' - hBand (ν_h) t x| ≤ (18 * M / t) * ‖x' - x‖`. -/
lemma hBand_lipschitz {h : E 3 → ℝ} (hh_m : Measurable h) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_le : ∀ x, h x ≤ M) (hh_int : Integrable h volume) (x x' : E 3) :
    |hBand (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x' -
      hBand (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x| ≤ (18 * M / t) * ‖x' - x‖ := by
  unfold hBand
  have h1 := gMoll_withDensity_lipschitz hh_m hM (show 0 < t / 2 by positivity) hh_nn hh_le hh_int x x'
  have h2 := gMoll_withDensity_lipschitz hh_m hM ht hh_nn hh_le hh_int x x'
  have htri : |(gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) (t / 2) x' -
        gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x') -
        (gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) (t / 2) x -
        gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x)| ≤
      |gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) (t / 2) x' -
        gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) (t / 2) x| +
      |gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x' -
        gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x| := by
    have hEq : (gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) (t / 2) x' -
          gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x') -
          (gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) (t / 2) x -
          gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x) =
        (gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) (t / 2) x' -
          gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) (t / 2) x) -
        (gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x' -
          gMoll (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x) := by ring
    rw [hEq]; exact abs_sub _ _
  have h18 : 6 * M / (t / 2) * ‖x' - x‖ + 6 * M / t * ‖x' - x‖ = 18 * M / t * ‖x' - x‖ := by
    field_simp [ht.ne']; ring
  linarith

/-- Exponential spatial tail of `hBand (ν_h) t` outside `closedBall 0 (2 * R₀)`. -/
lemma abs_hBand_tail_le {h : E 3 → ℝ} (hh_m : Measurable h) {R₀ M t : ℝ} (hR₀ : 1 ≤ R₀)
    (hM : 0 ≤ M) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_le : ∀ x, h x ≤ M)
    (hh_supp : ∀ x, x ∉ Metric.closedBall (0 : E 3) R₀ → h x = 0)
    {x : E 3} (hx : 2 * R₀ ≤ ‖x‖) :
    |hBand (volume.withDensity (fun w ↦ ENNReal.ofReal (h w))) t x| ≤
      (256 * volume.real (Metric.closedBall (0 : E 3) R₀)) * M * t * Real.exp (-‖x‖ ^ 2 / 16) := by
  let ν : Measure (E 3) := volume.withDensity (fun w ↦ ENNReal.ofReal (h w))
  have hm' : Measurable (fun w : E 3 ↦ ENNReal.ofReal (h w)) := ENNReal.measurable_ofReal.comp hh_m
  have hB_fin : volume (Metric.closedBall (0 : E 3) R₀) < ⊤ := measure_closedBall_lt_top
  have hτ_le : ∀ τ : ℝ, t / 2 ≤ τ → τ ≤ t →
      gMoll ν τ x ≤ (256 * volume.real (Metric.closedBall (0 : E 3) R₀)) * M * t * Real.exp (-‖x‖ ^ 2 / 16) := by
    intro τ hτlo hτhi
    have hτ : 0 < τ := by linarith
    unfold gMoll
    rw [integral_withDensity_eq_integral_toReal_smul hm' (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hdom_w : ∀ w : E 3,
        (ENNReal.ofReal (h w)).toReal • Real.exp (-‖x - w‖ ^ 2 / (2 * τ ^ 2)) ≤
        (Metric.closedBall (0 : E 3) R₀).indicator (fun _ ↦ M * Real.exp (-1 / (4 * t ^ 2) - ‖x‖ ^ 2 / 16)) w := by
      intro w
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hh_nn w)]
      by_cases hw : w ∈ Metric.closedBall (0 : E 3) R₀
      · rw [Set.indicator_of_mem hw]
        refine mul_le_mul (hh_le w) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hM
        have hw_le : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have hxw : ‖x‖ / 2 ≤ ‖x - w‖ := by have := norm_sub_norm_le x w; linarith
        have hxw2 : ‖x‖ ^ 2 / 4 ≤ ‖x - w‖ ^ 2 := by nlinarith [norm_nonneg x]
        have hτ2 : τ ^ 2 ≤ t ^ 2 := by nlinarith
        have h1 : ‖x‖ ^ 2 / (8 * t ^ 2) ≤ ‖x - w‖ ^ 2 / (2 * τ ^ 2) := by
          calc ‖x‖ ^ 2 / (8 * t ^ 2) = (‖x‖ ^ 2 / 4) / (2 * t ^ 2) := by ring
            _ ≤ ‖x - w‖ ^ 2 / (2 * t ^ 2) := div_le_div_of_nonneg_right hxw2 (by positivity)
            _ ≤ ‖x - w‖ ^ 2 / (2 * τ ^ 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        have hx2_ge4 : 4 ≤ ‖x‖ ^ 2 := by nlinarith
        have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
        have h2 : 1 / (4 * t ^ 2) + ‖x‖ ^ 2 / 16 ≤ ‖x‖ ^ 2 / (8 * t ^ 2) := by
          have ha : 1 / (4 * t ^ 2) ≤ ‖x‖ ^ 2 / (16 * t ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          have hb : ‖x‖ ^ 2 / 16 ≤ ‖x‖ ^ 2 / (16 * t ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
          linarith [show ‖x‖ ^ 2 / (16 * t ^ 2) + ‖x‖ ^ 2 / (16 * t ^ 2) = ‖x‖ ^ 2 / (8 * t ^ 2) by ring]
        rw [neg_div, neg_div]; linarith
      · rw [Set.indicator_of_notMem hw, hh_supp w hw, zero_mul]
    have hi_rhs : Integrable ((Metric.closedBall (0 : E 3) R₀).indicator
        (fun _ ↦ M * Real.exp (-1 / (4 * t ^ 2) - ‖x‖ ^ 2 / 16))) volume :=
      (integrableOn_const hB_fin.ne).integrable_indicator Metric.isClosed_closedBall.measurableSet
    have hi_lhs : Integrable (fun w : E 3 ↦ (ENNReal.ofReal (h w)).toReal • Real.exp (-‖x - w‖ ^ 2 / (2 * τ ^ 2))) volume :=
      hi_rhs.mono' ((ENNReal.measurable_toReal.comp hm').smul (by fun_prop : Continuous fun w : E 3 ↦
        Real.exp (-‖x - w‖ ^ 2 / (2 * τ ^ 2))).measurable).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)]
          simpa only [smul_eq_mul] using hdom_w w)
    have hint_le : ∫ w : E 3, (ENNReal.ofReal (h w)).toReal • Real.exp (-‖x - w‖ ^ 2 / (2 * τ ^ 2)) ∂volume ≤
        volume.real (Metric.closedBall (0 : E 3) R₀) * (M * Real.exp (-1 / (4 * t ^ 2)) * Real.exp (-‖x‖ ^ 2 / 16)) := by
      calc ∫ w : E 3, (ENNReal.ofReal (h w)).toReal • Real.exp (-‖x - w‖ ^ 2 / (2 * τ ^ 2)) ∂volume
          ≤ ∫ w : E 3, (Metric.closedBall (0 : E 3) R₀).indicator
              (fun _ ↦ M * Real.exp (-1 / (4 * t ^ 2) - ‖x‖ ^ 2 / 16)) w ∂volume :=
            integral_mono hi_lhs hi_rhs hdom_w
        _ = volume.real (Metric.closedBall (0 : E 3) R₀) * (M * Real.exp (-1 / (4 * t ^ 2) - ‖x‖ ^ 2 / 16)) := by
            rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul]
        _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
    have hcoeff : (2 * Real.pi * τ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-1 / (4 * t ^ 2)) ≤ 256 * t := by
      have hτ_inv : (2 * Real.pi * τ ^ 2) ^ (-(3 : ℝ) / 2) ≤ 8 * t ^ (-3 : ℤ) := by
        have h1 : 2 * Real.pi * (t / 2) ^ 2 ≤ 2 * Real.pi * τ ^ 2 := by
          have h2p : 0 ≤ 2 * Real.pi := by positivity
          have hsq : (t / 2) ^ 2 ≤ τ ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left hsq h2p
        have h2 : (2 * Real.pi * τ ^ 2) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * (t / 2) ^ 2) ^ (-(3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
        have h3 : (2 * Real.pi * (t / 2) ^ 2) ^ (-(3 : ℝ) / 2) ≤ ((t / 2) ^ 2) ^ (-(3 : ℝ) / 2) := by
          have h2pi : (t / 2) ^ 2 ≤ 2 * Real.pi * (t / 2) ^ 2 := by nlinarith [Real.pi_gt_three, sq_nonneg (t / 2)]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) h2pi (by norm_num)
        have h4 : ((t / 2) ^ 2) ^ (-(3 : ℝ) / 2) = 8 * t ^ (-3 : ℤ) := by
          rw [← Real.rpow_natCast (t / 2) 2, ← Real.rpow_mul (by positivity),
            show (2 : ℕ) * (-(3 : ℝ) / 2) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
            div_zpow, zpow_neg, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
          field_simp [ht0.ne']; norm_num
        linarith
      have hexp_le : Real.exp (-1 / (4 * t ^ 2)) ≤ 32 * t ^ 4 := by
        have h2 := Real.pow_div_factorial_le_exp (1 / (4 * t ^ 2)) (by positivity) 2
        have hfac : (2 : ℕ).factorial = 2 := by norm_num
        rw [hfac, Nat.cast_ofNat] at h2
        have hge : 1 / (32 * t ^ 4) ≤ Real.exp (1 / (4 * t ^ 2)) := by
          calc 1 / (32 * t ^ 4) = (1 / (4 * t ^ 2)) ^ 2 / 2 := by ring
            _ ≤ Real.exp (1 / (4 * t ^ 2)) := h2
        rw [neg_div, Real.exp_neg]
        calc (Real.exp (1 / (4 * t ^ 2)))⁻¹ ≤ (1 / (32 * t ^ 4))⁻¹ := inv_anti₀ (by positivity) hge
          _ = 32 * t ^ 4 := by field_simp [ht0.ne']
      have ht34 : (8 * t ^ (-3 : ℤ)) * (32 * t ^ 4) = 256 * t := by
        rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]; field_simp [ht0.ne']; ring
      calc (2 * Real.pi * τ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-1 / (4 * t ^ 2))
          ≤ (8 * t ^ (-3 : ℤ)) * (32 * t ^ 4) := mul_le_mul hτ_inv hexp_le (Real.exp_pos _).le (by positivity)
        _ = 256 * t := ht34
    calc (2 * Real.pi * τ ^ 2) ^ (-(3 : ℝ) / 2) *
          ∫ w : E 3, (ENNReal.ofReal (h w)).toReal • Real.exp (-‖x - w‖ ^ 2 / (2 * τ ^ 2)) ∂volume
        ≤ (2 * Real.pi * τ ^ 2) ^ (-(3 : ℝ) / 2) *
          (volume.real (Metric.closedBall (0 : E 3) R₀) * (M * Real.exp (-1 / (4 * t ^ 2)) * Real.exp (-‖x‖ ^ 2 / 16))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ((2 * Real.pi * τ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-1 / (4 * t ^ 2))) *
          (volume.real (Metric.closedBall (0 : E 3) R₀) * M * Real.exp (-‖x‖ ^ 2 / 16)) := by ring
      _ ≤ (256 * t) * (volume.real (Metric.closedBall (0 : E 3) R₀) * M * Real.exp (-‖x‖ ^ 2 / 16)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = _ := by ring
  unfold hBand
  have h1 := gMoll_nonneg ν (show 0 < t / 2 by positivity) x
  have h2 := hτ_le (t / 2) le_rfl (by linarith)
  have h3 := gMoll_nonneg ν ht0 x
  have h4 := hτ_le t (by linarith) le_rfl
  rw [abs_le]; constructor <;> linarith

/-- Line integral bounds for `hBand (ν_h) t` along any orthogonalized line `s ↦ orthoBase y c + s • unitDir c`:
1. Tail over `{|s| ≥ 2 * R₀}` is `≤ C_line_tail * M * t`,
2. Full line integral over `ℝ` is `≤ (4 * R₀ + C_line_tail) * M`,
3. Fiber integral `∫ u, |hBand (u, y₀ + c₀ u, y₁ + c₁ u)| du ≤ ∫ s, |hBand (orthoBase y c + s • unitDir c)| ds`. -/
lemma line_integral_hBand_bounds {h : E 3 → ℝ} (hh_m : Measurable h) {R₀ M t : ℝ} (hR₀ : 1 ≤ R₀)
    (hM : 0 ≤ M) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_le : ∀ x, h x ≤ M) (hh_int : Integrable h volume)
    (hh_supp : ∀ x, x ∉ Metric.closedBall (0 : E 3) R₀ → h x = 0) (y c : E 2) :
    let ν := volume.withDensity (fun w ↦ ENNReal.ofReal (h w))
    let C_tail_line : ℝ := 256 * volume.real (Metric.closedBall (0 : E 3) R₀) * Real.sqrt (16 * Real.pi)
    Integrable (fun s : ℝ ↦ |hBand ν t (orthoBase y c + s • unitDir c)|) volume ∧
    (∫ s in {s : ℝ | 2 * R₀ ≤ |s|}, |hBand ν t (orthoBase y c + s • unitDir c)| ∂volume ≤ C_tail_line * M * t) ∧
    (∫ s : ℝ, |hBand ν t (orthoBase y c + s • unitDir c)| ∂volume ≤ (4 * R₀ + C_tail_line) * M) ∧
    (∫ u : ℝ, |hBand ν t (WithLp.toLp 2 (Fin.cases u (fun i : Fin 2 ↦ y i + c i * u)))| ∂volume ≤
      ∫ s : ℝ, |hBand ν t (orthoBase y c + s • unitDir c)| ∂volume) := by
  intro ν C_tail_line
  haveI : IsFiniteMeasure ν := ⟨by
    dsimp [ν]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn)).ge ENNReal.ofReal_lt_top⟩
  have hcont : Continuous (hBand ν t) :=
    (continuous_gMoll ν (by positivity)).sub (continuous_gMoll ν ht0)
  have hgauss1d_int : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 16 : ℝ) * s ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hgauss1d_val : ∫ s : ℝ, Real.exp (-(1 / 16 : ℝ) * s ^ 2) ∂volume = Real.sqrt (16 * Real.pi) := by
    rw [integral_gaussian (1 / 16 : ℝ)]; congr 1; ring
  have hS_meas : MeasurableSet {s : ℝ | 2 * R₀ ≤ |s|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hpt_tail : ∀ s ∈ {s : ℝ | 2 * R₀ ≤ |s|},
      |hBand ν t (orthoBase y c + s • unitDir c)| ≤
      (256 * volume.real (Metric.closedBall (0 : E 3) R₀)) * M * t * Real.exp (-(1 / 16 : ℝ) * s ^ 2) := by
    intro s hs
    have hnorm : 2 * R₀ ≤ ‖orthoBase y c + s • unitDir c‖ :=
      hs.trans (norm_orthoBase_add_smul_ge y c s)
    refine (abs_hBand_tail_le hh_m hR₀ hM ht0 ht1 hh_nn hh_le hh_supp hnorm).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : s ^ 2 ≤ ‖orthoBase y c + s • unitDir c‖ ^ 2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_orthoBase_add_smul_ge y c s) 2
    linarith
  have hi_tail : IntegrableOn (fun s : ℝ ↦ |hBand ν t (orthoBase y c + s • unitDir c)|) {s : ℝ | 2 * R₀ ≤ |s|} volume :=
    (hgauss1d_int.const_mul _).integrableOn.mono'
      (by fun_prop : Continuous fun s : ℝ ↦ |hBand ν t (orthoBase y c + s • unitDir c)|).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hS_meas] with s hs; rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt_tail s hs)
  have hi_core : IntegrableOn (fun s : ℝ ↦ |hBand ν t (orthoBase y c + s • unitDir c)|) {s : ℝ | 2 * R₀ ≤ |s|}ᶜ volume := by
    have hsub : {s : ℝ | 2 * R₀ ≤ |s|}ᶜ ⊆ Icc (-(2 * R₀)) (2 * R₀) := fun s hs ↦ by
      simp only [mem_compl_iff, mem_setOf_eq, not_le] at hs; exact abs_le.mp hs.le
    exact ((by fun_prop : Continuous fun s : ℝ ↦ |hBand ν t (orthoBase y c + s • unitDir c)|).continuousOn.integrableOn_Icc).mono_set hsub
  have hi_all : Integrable (fun s : ℝ ↦ |hBand ν t (orthoBase y c + s • unitDir c)|) volume := by
    rw [← integrableOn_univ, ← union_compl_self {s : ℝ | 2 * R₀ ≤ |s|}]
    exact hi_tail.union hi_core
  have htail_bd : ∫ s in {s : ℝ | 2 * R₀ ≤ |s|}, |hBand ν t (orthoBase y c + s • unitDir c)| ∂volume ≤
      C_tail_line * M * t := by
    calc ∫ s in {s : ℝ | 2 * R₀ ≤ |s|}, |hBand ν t (orthoBase y c + s • unitDir c)| ∂volume
        ≤ ∫ s in {s : ℝ | 2 * R₀ ≤ |s|},
            (256 * volume.real (Metric.closedBall (0 : E 3) R₀)) * M * t * Real.exp (-(1 / 16 : ℝ) * s ^ 2) ∂volume :=
          setIntegral_mono_on hi_tail (hgauss1d_int.const_mul _).integrableOn hS_meas hpt_tail
      _ ≤ ∫ s : ℝ, (256 * volume.real (Metric.closedBall (0 : E 3) R₀)) * M * t *
            Real.exp (-(1 / 16 : ℝ) * s ^ 2) ∂volume :=
          setIntegral_le_integral (hgauss1d_int.const_mul _) (ae_of_all _ fun _ ↦ by positivity)
      _ = C_tail_line * M * t := by rw [integral_const_mul, hgauss1d_val]; dsimp [C_tail_line]; ring
  have hcore_bd : ∫ s in {s : ℝ | 2 * R₀ ≤ |s|}ᶜ, |hBand ν t (orthoBase y c + s • unitDir c)| ∂volume ≤
      4 * R₀ * M := by
    have hsub : {s : ℝ | 2 * R₀ ≤ |s|}ᶜ ⊆ Icc (-(2 * R₀)) (2 * R₀) := fun s hs ↦ by
      simp only [mem_compl_iff, mem_setOf_eq, not_le] at hs; exact abs_le.mp hs.le
    calc ∫ s in {s : ℝ | 2 * R₀ ≤ |s|}ᶜ, |hBand ν t (orthoBase y c + s • unitDir c)| ∂volume
        ≤ ∫ s in Icc (-(2 * R₀)) (2 * R₀), |hBand ν t (orthoBase y c + s • unitDir c)| ∂volume :=
          setIntegral_mono_set ((by fun_prop : Continuous fun s : ℝ ↦
            |hBand ν t (orthoBase y c + s • unitDir c)|).continuousOn.integrableOn_Icc)
            (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall hsub)
      _ ≤ ∫ _s in Icc (-(2 * R₀)) (2 * R₀), M ∂volume :=
          setIntegral_mono_on ((by fun_prop : Continuous fun s : ℝ ↦
            |hBand ν t (orthoBase y c + s • unitDir c)|).continuousOn.integrableOn_Icc)
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc fun s _ ↦ abs_hBand_le hh_m hM ht0 hh_nn hh_le hh_int _
      _ = 4 * R₀ * M := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]; ring
  have hfull_bd : ∫ s : ℝ, |hBand ν t (orthoBase y c + s • unitDir c)| ∂volume ≤ (4 * R₀ + C_tail_line) * M := by
    rw [← integral_add_compl hS_meas hi_all]
    have ht_le : C_tail_line * M * t ≤ C_tail_line * M :=
      mul_le_of_le_one_right (by positivity) ht1
    linarith
  have hfiber_le : ∫ u : ℝ, |hBand ν t (WithLp.toLp 2 (Fin.cases u (fun i : Fin 2 ↦ y i + c i * u)))| ∂volume ≤
      ∫ s : ℝ, |hBand ν t (orthoBase y c + s • unitDir c)| ∂volume := by
    set ρ : ℝ := Real.sqrt (1 + ‖c‖ ^ 2)
    have hρ1 : 1 ≤ ρ := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [sq_nonneg ‖c‖]
    have hρ0 : 0 < ρ := by linarith
    set s₀ : ℝ := inner ℝ (liftY y) (unitDir c)
    have hpt_u : ∀ u : ℝ,
        WithLp.toLp 2 (Fin.cases u (fun i : Fin 2 ↦ y i + c i * u)) =
        orthoBase y c + (ρ * u + s₀) • unitDir c := by
      intro u; ext j
      have h1 : orthoBase y c + (ρ * u + s₀) • unitDir c = liftY y + (ρ * u) • unitDir c := by
        unfold orthoBase; rw [add_smul]; abel
      rw [h1]
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · change u = 0 + ρ * u * (ρ⁻¹ * 1)
        rw [zero_add, mul_one]; field_simp [hρ0.ne']
      · change y i + c i * u = y i + ρ * u * (ρ⁻¹ * c i)
        field_simp [hρ0.ne']
    simp_rw [hpt_u]
    have hsub : ∫ u : ℝ, |hBand ν t (orthoBase y c + (ρ * u + s₀) • unitDir c)| ∂volume =
        ρ⁻¹ * ∫ s : ℝ, |hBand ν t (orthoBase y c + s • unitDir c)| ∂volume := by
      have h1 := Measure.integral_comp_mul_left
        (fun v : ℝ ↦ |hBand ν t (orthoBase y c + (v + s₀) • unitDir c)|) ρ
      rw [abs_inv, abs_of_pos hρ0, smul_eq_mul, integral_add_right_eq_self
        (fun s : ℝ ↦ |hBand ν t (orthoBase y c + s • unitDir c)|) s₀] at h1
      exact h1
    rw [hsub]
    exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ abs_nonneg _)
      ((inv_le_one₀ hρ0).mpr hρ1)
  exact ⟨hi_all, htail_bd, hfull_bd, hfiber_le⟩

/-! ### Part 2: Pointwise GWZ Bad-Direction Measure Bound (`volume_badDir_le`) -/

/-- For a unit vector `v` and base point `p`, `deltaTube δ p v` has volume at least `δ²` (`0 < δ ≤ 1`). -/
private lemma volume_deltaTube_ge {δ : ℝ} (hδ0 : 0 < δ) {p v : E 3} (hv : ‖v‖ = 1) :
    ENNReal.ofReal (δ ^ 2) ≤ (volume : Measure (E 3)) (deltaTube δ p v) := by
  -- Use Householder isometry `e₀ ↦ v` (same construction as in `MatchStep4_GWZSep`):
  -- even simpler, embed `Icc 0 1 × Icc (-δ/2) (δ/2) × Icc (-δ/2) (δ/2)` via any linear isometry `L` with `L e₀ = v`!
  -- Construct `L : E 3 ≃ₗᵢ[ℝ] E 3` sending `e₀ ↦ v`:
  let e0 : E 3 := WithLp.toLp 2 (Pi.single (0 : Fin 3) (1 : ℝ))
  have hex_L : ∃ L : E 3 ≃ₗᵢ[ℝ] E 3, L e0 = v := by
    by_cases hve : v = e0
    · exact ⟨LinearIsometryEquiv.refl ℝ (E 3), hve.symm⟩
    · set u : E 3 := v - e0
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hve
      set s : ℝ := ‖u‖ ^ 2
      have hs_pos : 0 < s := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      let f : E 3 →ₗ[ℝ] E 3 := LinearMap.id - (((2 / s) • (innerSL ℝ u)).smulRight u).toLinearMap
      have hf_apply : ∀ x : E 3, f x = x - ((2 / s) * inner ℝ u x) • u := fun x ↦ by simp [f, smul_assoc]
      have hff : ∀ x : E 3, f (f x) = x := fun x ↦ by
        rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hs_eq : ‖u‖ ^ 2 = s := rfl; rw [hs_eq]
        have hcoef : 2 / s * (inner ℝ u x - 2 / s * inner ℝ u x * s) = -(2 / s * inner ℝ u x) := by
          field_simp [hs_pos.ne']; ring
        rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
      have hnorm : ∀ x : E 3, ‖f x‖ = ‖x‖ := fun x ↦ by
        have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            inner_smul_right, real_inner_comm x u]
          have hs_eq : ‖u‖ ^ 2 = s := rfl; rw [hs_eq]; field_simp [hs_pos.ne']; ring
        nlinarith [norm_nonneg (f x), norm_nonneg x]
      refine ⟨⟨LinearEquiv.ofLinearMap f f (LinearMap.ext hff) (LinearMap.ext hff), hnorm⟩, ?_⟩
      change f e0 = v; rw [hf_apply]
      have he0_sq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [e0, Pi.single_apply]
      have hdot : 2 * inner ℝ u e0 = -s := by
        have hsq : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
        have hsub : s = ‖v‖ ^ 2 - 2 * inner ℝ v e0 + ‖e0‖ ^ 2 := by dsimp [s, u]; rw [norm_sub_sq_real]
        have hin : inner ℝ u e0 = inner ℝ v e0 - ‖e0‖ ^ 2 := by dsimp [u]; rw [inner_sub_left, real_inner_self_eq_norm_sq]
        linarith
      have hcoef : 2 / s * inner ℝ u e0 = -1 := by
        rw [show 2 / s * inner ℝ u e0 = (2 * inner ℝ u e0) / s by ring, hdot]; field_simp [hs_pos.ne']
      rw [hcoef, neg_one_smul, sub_neg_eq_add]; dsimp [u]; abel
  obtain ⟨L, hL⟩ := hex_L
  let boxIn : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i : Fin 3 ↦
    if i = 0 then Icc (0 : ℝ) 1 else Icc (-(δ / 2)) (δ / 2)
  have hsub : (fun w ↦ p + L (WithLp.toLp 2 w)) '' boxIn ⊆ deltaTube δ p v := by
    rintro _ ⟨w, hw, rfl⟩
    rw [deltaTube, Metric.mem_thickening_iff]
    refine ⟨p + (w 0) • v, ⟨w 0, by simpa using hw 0 (mem_univ 0), rfl⟩, ?_⟩
    rw [dist_eq_norm, show p + L (WithLp.toLp 2 w) - (p + w 0 • v) = L (WithLp.toLp 2 w - w 0 • e0) by
      rw [map_sub, map_smul, hL]; abel, L.norm_map]
    have h1 : |w 1| ≤ δ / 2 := abs_le.mpr (by simpa using hw 1 (mem_univ 1))
    have h2 : |w 2| ≤ δ / 2 := abs_le.mpr (by simpa using hw 2 (mem_univ 2))
    have hsq : ‖WithLp.toLp 2 w - w 0 • e0‖ ^ 2 < δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [e0, PiLp.sub_apply, PiLp.smul_apply, Pi.single_apply, ite_true, Fin.isValue,
        Fin.reduceEq, ite_false, smul_eq_mul, mul_one, mul_zero, sub_self, sub_zero, norm_zero,
        zero_pow two_ne_zero, zero_add, Real.norm_eq_abs]
      have h1s := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2s := pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith [sq_pos_of_pos hδ0]
    nlinarith [norm_nonneg (WithLp.toLp 2 w - w 0 • e0)]
  have hvol_box : (volume : Measure (Fin 3 → ℝ)) boxIn = ENNReal.ofReal (δ ^ 2) := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) boxIn = _
    rw [Measure.pi_pi, Fin.prod_univ_three]
    simp only [ite_true, Fin.isValue, Fin.reduceEq, ite_false, Real.volume_Icc, sub_zero,
      show δ / 2 - -(δ / 2) = δ by ring, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hδ0.le, sq]
  have hvol_img : (volume : Measure (E 3)) ((fun w ↦ p + L (WithLp.toLp 2 w)) '' boxIn) =
      (volume : Measure (Fin 3 → ℝ)) boxIn := by
    have hEq : (fun w ↦ p + L (WithLp.toLp 2 w)) '' boxIn =
        (fun y ↦ -p + y) ⁻¹' (L '' (WithLp.toLp 2 '' boxIn)) := by
      ext y; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨WithLp.toLp 2 w, ⟨w, hw, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩; exact ⟨w, hw, (eq_add_of_neg_add_eq h.symm).symm⟩
    rw [hEq, MeasureTheory.measure_preimage_add]
    have hcomp_box : IsCompact boxIn := isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
    have h1 : (volume : Measure (E 3)) (L '' (WithLp.toLp 2 '' boxIn)) =
        (volume : Measure (E 3)) (WithLp.toLp 2 '' boxIn) := by
      have hmp := L.symm.measurePreserving
      have hpre : L.symm ⁻¹' (WithLp.toLp 2 '' boxIn) = L '' (WithLp.toLp 2 '' boxIn) := by
        ext y; constructor
        · intro hy; exact ⟨L.symm y, hy, by simp⟩
        · rintro ⟨x, hx, rfl⟩; simpa using hx
      rw [← hpre]
      exact hmp.measure_preimage (hcomp_box.image (PiLp.continuous_toLp 2 _)).isClosed.measurableSet.nullMeasurableSet
    rw [h1]
    have hmp2 := PiLp.volume_preserving_ofLp (Fin 3)
    have hpre2 : WithLp.ofLp ⁻¹' boxIn = WithLp.toLp 2 '' boxIn := by
      ext y; constructor
      · intro hy; exact ⟨y.ofLp, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [← hpre2]
    exact hmp2.measure_preimage hcomp_box.isClosed.measurableSet.nullMeasurableSet
  rw [← hvol_box, ← hvol_img]
  exact measure_mono hsub

/-- Volume of a thickened 1D measurable subset `S ⊆ Icc 0 1` inside `deltaTube δ p v`:
`volume {w ∈ deltaTube δ p v | ∃ s ∈ S, ‖w - (p + s • v)‖ ≤ δ / 2 * √2} ≥ (volume S) * ofReal (δ^2 / 4)`. -/
private lemma volume_thickened_1d_ge {δ : ℝ} (hδ0 : 0 < δ) {p v : E 3} (hv : ‖v‖ = 1)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Icc (0 : ℝ) 1) :
    (volume : Measure ℝ) S * ENNReal.ofReal (δ ^ 2 / 4) ≤
      (volume : Measure (E 3)) {w ∈ deltaTube δ p v | ∃ s ∈ S, ‖w - (p + s • v)‖ ≤ δ} := by
  let e0 : E 3 := WithLp.toLp 2 (Pi.single (0 : Fin 3) (1 : ℝ))
  have hex_L : ∃ L : E 3 ≃ₗᵢ[ℝ] E 3, L e0 = v := by
    by_cases hve : v = e0
    · exact ⟨LinearIsometryEquiv.refl ℝ (E 3), hve.symm⟩
    · set u : E 3 := v - e0
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hve
      set s : ℝ := ‖u‖ ^ 2
      have hs_pos : 0 < s := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      let f : E 3 →ₗ[ℝ] E 3 := LinearMap.id - (((2 / s) • (innerSL ℝ u)).smulRight u).toLinearMap
      have hf_apply : ∀ x : E 3, f x = x - ((2 / s) * inner ℝ u x) • u := fun x ↦ by simp [f, smul_assoc]
      have hff : ∀ x : E 3, f (f x) = x := fun x ↦ by
        rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hs_eq : ‖u‖ ^ 2 = s := rfl; rw [hs_eq]
        have hcoef : 2 / s * (inner ℝ u x - 2 / s * inner ℝ u x * s) = -(2 / s * inner ℝ u x) := by
          field_simp [hs_pos.ne']; ring
        rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
      have hnorm : ∀ x : E 3, ‖f x‖ = ‖x‖ := fun x ↦ by
        have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            inner_smul_right, real_inner_comm x u]
          have hs_eq : ‖u‖ ^ 2 = s := rfl; rw [hs_eq]; field_simp [hs_pos.ne']; ring
        nlinarith [norm_nonneg (f x), norm_nonneg x]
      refine ⟨⟨LinearEquiv.ofLinearMap f f (LinearMap.ext hff) (LinearMap.ext hff), hnorm⟩, ?_⟩
      change f e0 = v; rw [hf_apply]
      have he0_sq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [e0, Pi.single_apply]
      have hdot : 2 * inner ℝ u e0 = -s := by
        have hsq : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
        have hsub : s = ‖v‖ ^ 2 - 2 * inner ℝ v e0 + ‖e0‖ ^ 2 := by dsimp [s, u]; rw [norm_sub_sq_real]
        have hin : inner ℝ u e0 = inner ℝ v e0 - ‖e0‖ ^ 2 := by dsimp [u]; rw [inner_sub_left, real_inner_self_eq_norm_sq]
        linarith
      have hcoef : 2 / s * inner ℝ u e0 = -1 := by
        rw [show 2 / s * inner ℝ u e0 = (2 * inner ℝ u e0) / s by ring, hdot]; field_simp [hs_pos.ne']
      rw [hcoef, neg_one_smul, sub_neg_eq_add]; dsimp [u]; abel
  obtain ⟨L, hL⟩ := hex_L
  let boxS : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i : Fin 3 ↦
    if i = 0 then S else Icc (-(δ / 4)) (δ / 4)
  have hboxS_meas : MeasurableSet boxS :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs; exact hS_meas; exact measurableSet_Icc
  have hsub : (fun w ↦ p + L (WithLp.toLp 2 w)) '' boxS ⊆
      {w ∈ deltaTube δ p v | ∃ s ∈ S, ‖w - (p + s • v)‖ ≤ δ} := by
    rintro _ ⟨w, hw, rfl⟩
    have hw0 : w 0 ∈ S := by simpa using hw 0 (mem_univ 0)
    have h1 : |w 1| ≤ δ / 4 := abs_le.mpr (by simpa using hw 1 (mem_univ 1))
    have h2 : |w 2| ≤ δ / 4 := abs_le.mpr (by simpa using hw 2 (mem_univ 2))
    have hdist : ‖(p + L (WithLp.toLp 2 w)) - (p + w 0 • v)‖ < δ := by
      rw [show p + L (WithLp.toLp 2 w) - (p + w 0 • v) = L (WithLp.toLp 2 w - w 0 • e0) by
        rw [map_sub, map_smul, hL]; abel, L.norm_map]
      have hsq : ‖WithLp.toLp 2 w - w 0 • e0‖ ^ 2 < δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [e0, PiLp.sub_apply, PiLp.smul_apply, Pi.single_apply, ite_true, Fin.isValue,
          Fin.reduceEq, ite_false, smul_eq_mul, mul_one, mul_zero, sub_self, sub_zero, norm_zero,
          zero_pow two_ne_zero, zero_add, Real.norm_eq_abs]
        have h1s := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h2s := pow_le_pow_left₀ (abs_nonneg _) h2 2
        nlinarith [sq_pos_of_pos hδ0]
      nlinarith [norm_nonneg (WithLp.toLp 2 w - w 0 • e0)]
    refine ⟨?_, w 0, hw0, hdist.le⟩
    rw [deltaTube, Metric.mem_thickening_iff]
    exact ⟨p + w 0 • v, ⟨w 0, hS_sub hw0, rfl⟩, by rwa [dist_eq_norm]⟩
  have hvol_box : (volume : Measure (Fin 3 → ℝ)) boxS = (volume : Measure ℝ) S * ENNReal.ofReal (δ ^ 2 / 4) := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) boxS = _
    rw [Measure.pi_pi, Fin.prod_univ_three]
    simp only [ite_true, Fin.isValue, Fin.reduceEq, ite_false, Real.volume_Icc,
      show δ / 4 - -(δ / 4) = δ / 2 by ring]
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  have hvol_img : (volume : Measure (E 3)) ((fun w ↦ p + L (WithLp.toLp 2 w)) '' boxS) =
      (volume : Measure (Fin 3 → ℝ)) boxS := by
    have hEq : (fun w ↦ p + L (WithLp.toLp 2 w)) '' boxS =
        (fun y ↦ -p + y) ⁻¹' (L '' (WithLp.toLp 2 '' boxS)) := by
      ext y; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨WithLp.toLp 2 w, ⟨w, hw, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩; exact ⟨w, hw, (eq_add_of_neg_add_eq h.symm).symm⟩
    rw [hEq, MeasureTheory.measure_preimage_add]
    have hmeas_toLp : MeasurableSet (WithLp.toLp 2 '' boxS) := by
      have hpre : WithLp.ofLp ⁻¹' boxS = WithLp.toLp 2 '' boxS := by
        ext y; constructor; intro hy; exact ⟨y.ofLp, hy, rfl⟩; rintro ⟨x, hx, rfl⟩; exact hx
      rw [← hpre]; exact (PiLp.continuous_ofLp 2 _).measurable hboxS_meas
    have h1 : (volume : Measure (E 3)) (L '' (WithLp.toLp 2 '' boxS)) =
        (volume : Measure (E 3)) (WithLp.toLp 2 '' boxS) := by
      have hmp := L.symm.measurePreserving
      have hpre : L.symm ⁻¹' (WithLp.toLp 2 '' boxS) = L '' (WithLp.toLp 2 '' boxS) := by
        ext y; constructor; intro hy; exact ⟨L.symm y, hy, by simp⟩; rintro ⟨x, hx, rfl⟩; simpa using hx
      rw [← hpre]; exact hmp.measure_preimage hmeas_toLp.nullMeasurableSet
    rw [h1]
    have hmp2 := PiLp.volume_preserving_ofLp (Fin 3)
    have hpre2 : WithLp.ofLp ⁻¹' boxS = WithLp.toLp 2 '' boxS := by
      ext y; constructor; intro hy; exact ⟨y.ofLp, hy, rfl⟩; rintro ⟨x, hx, rfl⟩; exact hx
    rw [← hpre2]; exact hmp2.measure_preimage hboxS_meas.nullMeasurableSet
  rw [← hvol_box, ← hvol_img]
  exact measure_mono hsub

set_option maxHeartbeats 600000 in
/-- **Pointwise-in-`h` GWZ Bad-Direction Estimate & Fiber-Sup Bound:**
Given `hGWZ : GWZShadingEstimate`, `γ ∈ (0, 1)`, `b > 0`, `R₀ ≥ 1`, there exist `κ > 0`
(with `κ < γ / 10` and `κ < γ / 4`), `t₀ ∈ (0, 1]`, and `C_gwz > 0` such that for EVERY `0 < t ≤ 1`,
`M_tr > 0`, and measurable `h : E 3 → ℝ` with `0 ≤ h ≤ M_tr` and `supp(h) ⊆ closedBall 0 R₀`:
`∫⁻ c in {c : E 2 | ∀ i, |c i| ≤ b}, supFiberL1 c (hBand ν_h t) ∂volume ≤`
`  ENNReal.ofReal (C_gwz * M_tr * t ^ κ) +`
`  ENNReal.ofReal (C_gwz * M_tr⁻¹ * t ^ (κ - γ)) * ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume`! -/
theorem gwz_fiber_sup_bound (hGWZ : GWZShadingEstimate) {γ b R₀ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hb : 0 < b) (hR₀ : 1 ≤ R₀) :
    ∃ κ > (0 : ℝ), κ < γ / 10 ∧ ∃ C_gwz > (0 : ℝ),
      ∀ (t M_tr : ℝ), 0 < t → t ≤ 1 → 0 < M_tr →
      ∀ (h : E 3 → ℝ), Measurable h → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ M_tr) →
        (∀ x, x ∉ Metric.closedBall (0 : E 3) R₀ → h x = 0) →
        let ν_h := volume.withDensity (fun w ↦ ENNReal.ofReal (h w))
        ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, supFiberL1 c (hBand ν_h t) ∂volume ≤
          ENNReal.ofReal (C_gwz * M_tr * t ^ κ) +
          ENNReal.ofReal (C_gwz * M_tr⁻¹ * t ^ (κ - γ)) *
            ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := by
  -- 1. Call `gwz_dir_separated` with `β = γ / 4`:
  obtain ⟨η, hη0, δ₀, hδ₀_pos, hgwz⟩ := gwz_dir_separated hGWZ (γ / 4) (by positivity)
  set κ : ℝ := min (γ / 20) (η / 4)
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ_lt_γ10 : κ < γ / 10 := (min_le_left _ _).trans_lt (by linarith)
  have hκ_lt_η2 : κ < η / 2 := (min_le_right _ _).trans_lt (by linarith)
  -- Fixed geometric constants depending ONLY on `R₀, b, γ, η, δ₀`:
  set C_tail_line : ℝ := 256 * volume.real (Metric.closedBall (0 : E 3) R₀) * Real.sqrt (16 * Real.pi)
  have hC_tail_nn : 0 ≤ C_tail_line := by positivity
  set C_line : ℝ := 4 * R₀ + C_tail_line
  have hC_line_pos : 0 < C_line := by linarith
  set N_seg : ℕ := Nat.ceil (4 * R₀)
  have hN_pos : 0 < N_seg := Nat.ceil_pos.mpr (by linarith)
  have hN_real : (1 : ℝ) ≤ (N_seg : ℝ) := by exact_mod_cast hN_pos
  have hN_ge : 4 * R₀ ≤ (N_seg : ℝ) := Nat.le_ceil _
  set c_lip : ℝ := 1 / (144 * (N_seg : ℝ))
  have hc_lip : 0 < c_lip := by positivity
  set C_b : ℝ := 2 * (1 + 2 * b ^ 2)
  have hC_b : 2 ≤ C_b := by dsimp [C_b]; nlinarith [sq_nonneg b]
  -- Choose `t₀ ∈ (0, 1]` small enough so that for all `0 < t ≤ t₀`:
  -- (i) `C_tail_line * t ≤ t^κ / 2` (i.e. `t^{1 - κ} ≤ 1 / (2 * (C_tail_line + 1))`),
  -- (ii) `δ = c_lip * t^{1 + κ} ≤ min δ₀ (1 / (4 * C_b))` (so `δ ≤ δ₀`, `δ ≤ 1`, and `5*δ`-sep makes tubes injective!),
  -- (iii) `t^κ / (192 * N_seg) ≥ δ^η` (since `κ < (1 + κ) * η / 2`!).
  have h1mκ : 0 < 1 - κ := by linarith
  have hexp_η : 0 < (1 + κ) * η - κ := by
    have hκ_le : κ ≤ η / 4 := min_le_right _ _
    nlinarith
  have ht_cond : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        C_tail_line * t ≤ t ^ κ / 2 ∧
        c_lip * t ^ (1 + κ) ≤ δ₀ ∧
        c_lip * t ^ (1 + κ) ≤ 1 / (4 * C_b) ∧
        (c_lip * t ^ (1 + κ)) ^ η ≤ t ^ κ / (384 * (N_seg : ℝ)) := by
    set t₁ : ℝ := (1 / (2 * (C_tail_line + 1))) ^ (1 / (1 - κ))
    set t₂ : ℝ := min (δ₀ / (c_lip + 1)) (1 / (4 * C_b * (c_lip + 1)))
    set t₃ : ℝ := (1 / (384 * (N_seg : ℝ) * (c_lip ^ η + 1))) ^ (1 / ((1 + κ) * η - κ))
    set t₀ : ℝ := min (min t₁ t₂) (min t₃ 1)
    have ht₁_pos : 0 < t₁ := by positivity
    have ht₂_pos : 0 < t₂ := lt_min (by positivity) (by positivity)
    have ht₃_pos : 0 < t₃ := by positivity
    refine ⟨t₀, by positivity, (min_le_right _ _).trans (min_le_right _ _), fun t ht0 ht_le ↦ ?_⟩
    have ht_le1 : t ≤ 1 := ht_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have ht_le_t1 : t ≤ t₁ := ht_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have ht_le_t2 : t ≤ t₂ := ht_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have ht_le_t3 : t ≤ t₃ := ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht1k_le_t : t ^ (1 + κ) ≤ t := by
      calc t ^ (1 + κ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht_le1 (by linarith)
        _ = t := Real.rpow_one t
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : t ^ (1 - κ) ≤ 1 / (2 * (C_tail_line + 1)) := by
        calc t ^ (1 - κ) ≤ t₁ ^ (1 - κ) := Real.rpow_le_rpow ht0.le ht_le_t1 h1mκ.le
          _ = 1 / (2 * (C_tail_line + 1)) := by
              dsimp [t₁]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mκ.ne', Real.rpow_one]
      have h2 : C_tail_line * t ^ (1 - κ) ≤ 1 / 2 := by
        calc C_tail_line * t ^ (1 - κ) ≤ C_tail_line * (1 / (2 * (C_tail_line + 1))) :=
              mul_le_mul_of_nonneg_left h1 hC_tail_nn
          _ ≤ (C_tail_line + 1) * (1 / (2 * (C_tail_line + 1))) := by gcongr; linarith
          _ = 1 / 2 := by field_simp [(by positivity : C_tail_line + 1 ≠ 0)]
      have hpow : t ^ (1 - κ) * t ^ κ = t := by rw [← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one]
      calc C_tail_line * t = C_tail_line * (t ^ (1 - κ) * t ^ κ) := by rw [hpow]
        _ = C_tail_line * t ^ (1 - κ) * t ^ κ := by ring
        _ ≤ 1 / 2 * t ^ κ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le κ)
        _ = t ^ κ / 2 := by ring
    · have h1 : t ≤ δ₀ / (c_lip + 1) := ht_le_t2.trans (min_le_left _ _)
      calc c_lip * t ^ (1 + κ) ≤ c_lip * t := mul_le_mul_of_nonneg_left ht1k_le_t hc_lip.le
        _ ≤ (c_lip + 1) * (δ₀ / (c_lip + 1)) := mul_le_mul (by linarith) h1 ht0.le (by positivity)
        _ = δ₀ := by field_simp [(by positivity : c_lip + 1 ≠ 0)]
    · have h1 : t ≤ 1 / (4 * C_b * (c_lip + 1)) := ht_le_t2.trans (min_le_right _ _)
      calc c_lip * t ^ (1 + κ) ≤ c_lip * t := mul_le_mul_of_nonneg_left ht1k_le_t hc_lip.le
        _ ≤ (c_lip + 1) * (1 / (4 * C_b * (c_lip + 1))) := mul_le_mul (by linarith) h1 ht0.le (by positivity)
        _ = 1 / (4 * C_b) := by field_simp [(by positivity : c_lip + 1 ≠ 0)]
    · have h1 : t ^ ((1 + κ) * η - κ) ≤ 1 / (384 * (N_seg : ℝ) * (c_lip ^ η + 1)) := by
        calc t ^ ((1 + κ) * η - κ) ≤ t₃ ^ ((1 + κ) * η - κ) := Real.rpow_le_rpow ht0.le ht_le_t3 hexp_η.le
          _ = 1 / (384 * (N_seg : ℝ) * (c_lip ^ η + 1)) := by
              dsimp [t₃]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_η.ne', Real.rpow_one]
      have h2 : c_lip ^ η * t ^ ((1 + κ) * η - κ) ≤ 1 / (384 * (N_seg : ℝ)) := by
        calc c_lip ^ η * t ^ ((1 + κ) * η - κ) ≤ c_lip ^ η * (1 / (384 * (N_seg : ℝ) * (c_lip ^ η + 1))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (c_lip ^ η + 1) * (1 / (384 * (N_seg : ℝ) * (c_lip ^ η + 1))) := by gcongr; linarith
          _ = 1 / (384 * (N_seg : ℝ)) := by field_simp [(by positivity : c_lip ^ η + 1 ≠ 0)]
      rw [Real.mul_rpow hc_lip.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
      have hpow : t ^ ((1 + κ) * η - κ) * t ^ κ = t ^ ((1 + κ) * η) := by
        rw [← Real.rpow_add ht0, sub_add_cancel]
      calc c_lip ^ η * t ^ ((1 + κ) * η) = c_lip ^ η * t ^ ((1 + κ) * η - κ) * t ^ κ := by rw [mul_assoc, hpow]
        _ ≤ 1 / (384 * (N_seg : ℝ)) * t ^ κ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le κ)
        _ = t ^ κ / (384 * (N_seg : ℝ)) := by ring
  obtain ⟨t₀, ht₀_pos, ht₀_le1, ht₀_prop⟩ := ht_cond
  set V_box2 : ℝ := (2 * b) ^ 2
  set C_big_t : ℝ := V_box2 * C_line * t₀ ^ (-κ)
  set C_gwz_main : ℝ := C_line * (10 * C_b) ^ 2 * (c_lip ^ (-(γ / 4))) * (8 * (N_seg : ℝ)) ^ 2
  set C_gwz : ℝ := max (max (V_box2 + C_big_t) C_gwz_main) 1
  have hC_gwz : 0 < C_gwz := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨κ, hκ0, hκ_lt_γ10, C_gwz, hC_gwz, fun t M_tr ht0 ht1 hM_tr h hh_m hh_nn hh_le hh_supp ↦ ?_⟩
  intro ν_h
  have hB_fin : volume (Metric.closedBall (0 : E 3) R₀) < ⊤ := measure_closedBall_lt_top
  have hh_int : Integrable h volume := by
    have hi_ind : Integrable ((Metric.closedBall (0 : E 3) R₀).indicator (fun _ ↦ M_tr)) volume :=
      (integrableOn_const hB_fin.ne).integrable_indicator Metric.isClosed_closedBall.measurableSet
    refine hi_ind.mono' hh_m.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hh_nn x)]
    by_cases hx : x ∈ Metric.closedBall (0 : E 3) R₀
    · rw [Set.indicator_of_mem hx]; exact hh_le x
    · rw [Set.indicator_of_notMem hx, hh_supp x hx]
  haveI : IsFiniteMeasure ν_h := ⟨by
    dsimp [ν_h]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn)).ge ENNReal.ofReal_lt_top⟩
  let box2 : Set (E 2) := {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}
  have hbox2_meas : MeasurableSet box2 := by
    have hEq : box2 = ⋂ i : Fin 2, {c : E 2 | |c i| ≤ b} := by ext c; simp [box2]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const).measurableSet
  have hbox2_vol : (volume : Measure (E 2)) box2 = ENNReal.ofReal V_box2 := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 2)
    have hpre : box2 = WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 2 ↦ Icc (-b) b) := by
      ext c; simp [box2, abs_le, Pi.le_def, forall_and]
    rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
    change Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi, Fin.prod_univ_two, Real.volume_Icc, show b - -b = 2 * b by ring,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [V_box2]; ring
  -- Always `supFiberL1 c (hBand ν_h t) ≤ ofReal (C_line * M_tr)`:
  have hsup_le_Cline : ∀ c : E 2, supFiberL1 c (hBand ν_h t) ≤ ENNReal.ofReal (C_line * M_tr) := fun c ↦ by
    refine iSup_le fun y ↦ ENNReal.ofReal_le_ofReal ?_
    have hbds := line_integral_hBand_bounds hh_m hR₀ hM_tr.le ht0 ht1 hh_nn hh_le hh_int hh_supp y c
    exact hbds.2.2.2.trans hbds.2.2.1
  -- Case 1: Large `t > t₀` — trivial from `C_line * M_tr ≤ C_big_t * M_tr * t^κ`!
  by_cases ht_small : t ≤ t₀
  · -- Case 2: Small `t ≤ t₀` — full GWZ argument!
    obtain ⟨hcond_tail, hcond_δ₀, hcond_Cb, hcond_η⟩ := ht₀_prop t ht0 ht_small
    set δ : ℝ := c_lip * t ^ (1 + κ)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := hcond_Cb.trans (by
      rw [div_le_one (by positivity)]; linarith)
    let Bad : Set (E 2) := {c ∈ box2 | ∃ y : E 2, M_tr * t ^ κ <
      ∫ s : ℝ, |hBand ν_h t (orthoBase y c + s • unitDir c)| ∂volume}
    -- For every `c ∉ Bad`, `supFiberL1 c (hBand ν_h t) ≤ ofReal (M_tr * t ^ κ)`:
    have hgood_sup : ∀ c ∈ box2 \ Bad, supFiberL1 c (hBand ν_h t) ≤ ENNReal.ofReal (M_tr * t ^ κ) := by
      intro c ⟨hc_box, hc_notbad⟩
      refine iSup_le fun y ↦ ENNReal.ofReal_le_ofReal ?_
      have hnot : ¬ M_tr * t ^ κ < ∫ s : ℝ, |hBand ν_h t (orthoBase y c + s • unitDir c)| ∂volume :=
        fun hlt ↦ hc_notbad ⟨hc_box, y, hlt⟩
      have hbds := line_integral_hBand_bounds hh_m hR₀ hM_tr.le ht0 ht1 hh_nn hh_le hh_int hh_supp y c
      exact hbds.2.2.2.trans (not_lt.mp hnot)
    -- Step 2a: Prove `volume Bad ≤ ofReal (C_gwz_main / C_line * M_tr⁻² * t^(κ - γ) * ∫ (hBand ν_h t)²)`:
    -- First show that ANY `(5 * δ)`-unitDir-separated `S : Finset (E 2)` in `box2` has bounded cardinality!
    have hcard_bdd : ∃ N_max : ℕ, ∀ S : Finset (E 2),
        (↑S : Set (E 2)) ⊆ box2 →
        (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 5 * δ ≤ ‖unitDir c₁ - unitDir c₂‖) →
        S.card ≤ N_max := by
      set r_ball : ℝ := (5 * δ) / (2 * C_b)
      have hr_ball : 0 < r_ball := by positivity
      have hB_pos : 0 < (volume : Measure (E 2)) (Metric.ball (0 : E 2) r_ball) :=
        Measure.measure_pos_of_nonempty_interior _ (by
          rw [Metric.isOpen_ball.interior_eq]; exact ⟨0, Metric.mem_ball_self hr_ball⟩)
      have hB_fin : (volume : Measure (E 2)) (Metric.ball (0 : E 2) r_ball) ≠ ⊤ := measure_ball_lt_top.ne
      have hB_real_pos : 0 < ((volume : Measure (E 2)) (Metric.ball (0 : E 2) r_ball)).toReal :=
        ENNReal.toReal_pos hB_pos.ne' hB_fin
      set R_big : ℝ := b + r_ball + 1
      have hbig_fin : (volume : Measure (E 2)) (Metric.closedBall (0 : E 2) (2 * R_big)) ≠ ⊤ :=
        measure_closedBall_lt_top.ne
      refine ⟨Nat.ceil (((volume : Measure (E 2)) (Metric.closedBall (0 : E 2) (2 * R_big))).toReal /
          ((volume : Measure (E 2)) (Metric.ball (0 : E 2) r_ball)).toReal), fun S hS_box hS_sep ↦ ?_⟩
      have hdisj : Set.PairwiseDisjoint (↑S : Set (E 2)) (fun c ↦ Metric.ball c r_ball) := by
        intro c₁ hc₁ c₂ hc₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro w hw1 hw2
        have hd1 : ‖w - c₁‖ < r_ball := by simpa [Metric.mem_ball, dist_eq_norm] using hw1
        have hd2 : ‖w - c₂‖ < r_ball := by simpa [Metric.mem_ball, dist_eq_norm] using hw2
        have hc12 : ‖c₁ - c₂‖ < 2 * r_ball := by
          have htri : ‖c₁ - c₂‖ ≤ ‖w - c₁‖ + ‖w - c₂‖ := by
            have hEq : c₁ - c₂ = -(w - c₁) + (w - c₂) := by abel
            rw [hEq]; exact (norm_add_le _ _).trans (by rw [norm_neg])
          linarith
        have hlip := norm_sub_le_of_unitDir hb.le (hS_box hc₁) (hS_box hc₂)
        have hsep := hS_sep c₁ hc₁ c₂ hc₂ hne
        have h5 : 5 * δ ≤ C_b * ‖unitDir c₁ - unitDir c₂‖ := by nlinarith
        -- Wait: `norm_sub_le_of_unitDir` gives `‖c₁ - c₂‖ ≤ C_b * ‖unitDir c₁ - unitDir c₂‖`, we need LOWER bound on `‖c₁ - c₂‖`!
        -- Actually `‖unitDir c₁ - unitDir c₂‖ ≤ 2 * ‖c₁ - c₂‖`! Let's prove that in 4 lines!
        have hup : ‖unitDir c₁ - unitDir c₂‖ ≤ 2 * ‖c₁ - c₂‖ := by
          set u₁ : E 3 := WithLp.toLp 2 (Fin.cases (1 : ℝ) (fun i : Fin 2 ↦ c₁ i))
          set u₂ : E 3 := WithLp.toLp 2 (Fin.cases (1 : ℝ) (fun i : Fin 2 ↦ c₂ i))
          have hu1_norm : ‖u₁‖ = Real.sqrt (1 + ‖c₁‖ ^ 2) := by
            rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
            simp [u₁, Real.norm_eq_abs]
          have hu2_norm : ‖u₂‖ = Real.sqrt (1 + ‖c₂‖ ^ 2) := by
            rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
            simp [u₂, Real.norm_eq_abs]
          have hu1_ge1 : 1 ≤ ‖u₁‖ := by rw [hu1_norm, Real.le_sqrt (by norm_num) (by positivity)]; linarith [sq_nonneg ‖c₁‖]
          have hu2_ge1 : 1 ≤ ‖u₂‖ := by rw [hu2_norm, Real.le_sqrt (by norm_num) (by positivity)]; linarith [sq_nonneg ‖c₂‖]
          have hdiff_u : ‖u₁ - u₂‖ = ‖c₁ - c₂‖ := by
            have hsq : ‖u₁ - u₂‖ ^ 2 = ‖c₁ - c₂‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
              simp [u₁, u₂, Real.norm_eq_abs]
            nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (c₁ - c₂)]
          have hEq : unitDir c₁ - unitDir c₂ = ‖u₁‖⁻¹ • (u₁ - u₂) + (‖u₁‖⁻¹ - ‖u₂‖⁻¹) • u₂ := by
            unfold unitDir; rw [← hu1_norm, ← hu2_norm, smul_sub, sub_smul]; abel
          rw [hEq]
          calc ‖‖u₁‖⁻¹ • (u₁ - u₂) + (‖u₁‖⁻¹ - ‖u₂‖⁻¹) • u₂‖
              ≤ ‖‖u₁‖⁻¹ • (u₁ - u₂)‖ + ‖(‖u₁‖⁻¹ - ‖u₂‖⁻¹) • u₂‖ := norm_add_le _ _
            _ = ‖u₁‖⁻¹ * ‖u₁ - u₂‖ + |‖u₁‖⁻¹ - ‖u₂‖⁻¹| * ‖u₂‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.norm_eq_abs]
            _ = ‖u₁‖⁻¹ * ‖u₁ - u₂‖ + |‖u₂‖ - ‖u₁‖| / ‖u₁‖ := by
                have hinv : |‖u₁‖⁻¹ - ‖u₂‖⁻¹| * ‖u₂‖ = |‖u₂‖ - ‖u₁‖| / ‖u₁‖ := by
                  have h1 : ‖u₁‖⁻¹ - ‖u₂‖⁻¹ = (‖u₂‖ - ‖u₁‖) / (‖u₁‖ * ‖u₂‖) := by
                    field_simp [(by linarith : ‖u₁‖ ≠ 0), (by linarith : ‖u₂‖ ≠ 0)]
                  rw [h1, abs_div, abs_of_pos (by positivity : 0 < ‖u₁‖ * ‖u₂‖)]
                  field_simp [(by linarith : ‖u₂‖ ≠ 0)]
                rw [hinv]
            _ ≤ 1 * ‖u₁ - u₂‖ + ‖u₁ - u₂‖ / 1 := by
                have h1 : ‖u₁‖⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hu1_ge1
                have h2 : |‖u₂‖ - ‖u₁‖| ≤ ‖u₁ - u₂‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
                have h3 : |‖u₂‖ - ‖u₁‖| / ‖u₁‖ ≤ ‖u₁ - u₂‖ / 1 :=
                  div_le_div₀ (norm_nonneg _) h2 zero_lt_one hu1_ge1
                gcongr
            _ = 2 * ‖c₁ - c₂‖ := by rw [hdiff_u]; ring
        have h2r : 2 * r_ball = 5 * δ / C_b := by dsimp [r_ball]; ring
        have h10 : 2 * (5 * δ / C_b) ≤ 5 * δ := by
          rw [show 2 * (5 * δ / C_b) = (10 * δ) / C_b by ring, div_le_iff₀ (by linarith : 0 < C_b)]
          nlinarith [hC_b]
        linarith
      have hsub : (⋃ c ∈ S, Metric.ball c r_ball) ⊆ Metric.closedBall (0 : E 2) (2 * R_big) := by
        intro w hw
        obtain ⟨c, hcS, hwc⟩ := mem_iUnion₂.mp hw
        have hc_norm : ‖c‖ ≤ 2 * b := by
          have hsq : ‖c‖ ^ 2 ≤ (2 * b) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            have h0 : ‖c 0‖ ^ 2 ≤ b ^ 2 := by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_box hcS 0) 2
            have h1 : ‖c 1‖ ^ 2 ≤ b ^ 2 := by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_box hcS 1) 2
            nlinarith
          exact le_of_sq_le_sq hsq (by positivity)
        simp only [Metric.mem_ball, dist_eq_norm] at hwc
        simp only [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by simpa using norm_add_le (w - c) c
        dsimp [R_big]; linarith
      have hvol_sum : (S.card : ℝ≥0∞) * volume (Metric.ball (0 : E 2) r_ball) ≤
          volume (Metric.closedBall (0 : E 2) (2 * R_big)) := by
        calc (S.card : ℝ≥0∞) * volume (Metric.ball (0 : E 2) r_ball)
            = ∑ c ∈ S, volume (Metric.ball c r_ball) := by
              rw [Finset.sum_congr rfl fun c _ ↦ by
                have hEq : Metric.ball c r_ball = (fun w ↦ -c + w) ⁻¹' Metric.ball (0 : E 2) r_ball := by
                  ext w; simp [Metric.mem_ball, dist_eq_norm, add_comm, sub_eq_add_neg]
                rw [hEq, MeasureTheory.measure_preimage_add]]
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = volume (⋃ c ∈ S, Metric.ball c r_ball) :=
              (measure_biUnion_finset hdisj fun c _ ↦ Metric.isOpen_ball.measurableSet).symm
          _ ≤ volume (Metric.closedBall (0 : E 2) (2 * R_big)) := measure_mono hsub
      have hreal := ENNReal.toReal_mono hbig_fin hvol_sum
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
      have hdiv : (S.card : ℝ) ≤ (volume (Metric.closedBall (0 : E 2) (2 * R_big))).toReal /
          (volume (Metric.ball (0 : E 2) r_ball)).toReal := (le_div_iff₀ hB_real_pos).mpr hreal
      exact_mod_cast hdiv.trans (Nat.le_ceil _)
    --Wait: simplify that last line cleanly: `exact_mod_cast hdiv.trans (Nat.le_ceil _)`!
    -- Let's extract a maximal `(5 * δ)`-separated finite subset `S ⊆ Bad`!
    obtain ⟨N_max, hN_max⟩ := hcard_bdd
    let validCard : Finset ℕ := (Finset.range (N_max + 1)).filter fun n ↦
      ∃ S : Finset (E 2), S.card = n ∧ (↑S : Set (E 2)) ⊆ Bad ∧
        ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 5 * δ ≤ ‖unitDir c₁ - unitDir c₂‖
    have h0_mem : 0 ∈ validCard := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (Nat.succ_pos _), ∅, rfl, by simp, fun _ h ↦ by simp at h⟩
    set n_max := validCard.max' ⟨0, h0_mem⟩
    have hn_mem := Finset.max'_mem validCard ⟨0, h0_mem⟩
    obtain ⟨_, S, hS_card, hS_bad, hS_sep⟩ := Finset.mem_filter.mp hn_mem
    -- Covering property by maximality of `S`: every `c ∈ Bad` has `c' ∈ S` with `‖unitDir c - unitDir c'‖ < 5 * δ`!
    have hBad_cov : Bad ⊆ ⋃ c' ∈ S, Metric.closedBall c' (5 * C_b * δ) := by
      intro c hcBad
      by_contra hnot
      simp only [mem_iUnion, exists_prop, not_exists, not_and, Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
      have hc_not_S : c ∉ S := fun hcS ↦ by
        have hlt := hnot c hcS; rw [sub_self, norm_zero] at hlt; linarith [show (0 : ℝ) < 5 * C_b * δ by positivity]
      have hS'_sep : ∀ c₁ ∈ insert c S, ∀ c₂ ∈ insert c S, c₁ ≠ c₂ → 5 * δ ≤ ‖unitDir c₁ - unitDir c₂‖ := by
        intro c₁ hc₁ c₂ hc₂ hne
        rcases Finset.mem_insert.mp hc₁ with rfl | hc₁S <;> rcases Finset.mem_insert.mp hc₂ with rfl | hc₂S
        · exact absurd rfl hne
        · have hdist := hnot c₂ hc₂S
          have hlip := norm_sub_le_of_unitDir hb.le hcBad.1 (hS_bad hc₂S).1
          nlinarith
        · have hdist := hnot c₁ hc₁S
          have hlip := norm_sub_le_of_unitDir hb.le (hS_bad hc₁S).1 hcBad.1
          rw [norm_sub_rev] at hdist; nlinarith
        · exact hS_sep c₁ hc₁S c₂ hc₂S hne
      have hS'_sub : (↑(insert c S) : Set (E 2)) ⊆ Bad := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxS; exact hcBad; exact hS_bad hxS
      have hS'_card : (insert c S).card = S.card + 1 := Finset.card_insert_of_notMem hc_not_S
      have hle_Nmax : (insert c S).card ≤ N_max := hN_max (insert c S) (hS'_sub.trans fun _ h ↦ h.1) hS'_sep
      have hmem_v : S.card + 1 ∈ validCard := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_range.mpr (by omega), insert c S, hS'_card, hS'_sub, hS'_sep⟩
      have hle_nmax : S.card + 1 ≤ n_max := Finset.le_max' validCard _ hmem_v
      omega
    -- Volume of `Bad` bounded by `S.card * (10 * C_b * δ)²`:
    have hvol_Bad_card : (volume : Measure (E 2)) Bad ≤
        (S.card : ℝ≥0∞) * ENNReal.ofReal ((10 * C_b * δ) ^ 2) := by
      have hball_le : ∀ c' : E 2, volume (Metric.closedBall c' (5 * C_b * δ)) ≤ ENNReal.ofReal ((10 * C_b * δ) ^ 2) := by
        intro c'
        let Q2 : Set (E 2) := {w : E 2 | ∀ i : Fin 2, |w i - c' i| ≤ 5 * C_b * δ}
        have hsub : Metric.closedBall c' (5 * C_b * δ) ⊆ Q2 := fun w hw i ↦ by
          simp only [Metric.mem_closedBall, dist_eq_norm] at hw
          exact (PiLp.norm_apply_le (w - c') i).trans hw
        have hvol_Q2 : volume Q2 = ENNReal.ofReal ((10 * C_b * δ) ^ 2) := by
          have hshift : Q2 = (fun w ↦ -c' + w) ⁻¹' {u : E 2 | ∀ i : Fin 2, |u i| ≤ 5 * C_b * δ} := by
            ext w; simp [Q2, sub_eq_add_neg, add_comm]
          rw [hshift, MeasureTheory.measure_preimage_add]
          have hmp := PiLp.volume_preserving_ofLp (Fin 2)
          have hpre : {u : E 2 | ∀ i : Fin 2, |u i| ≤ 5 * C_b * δ} =
              WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 2 ↦ Icc (-(5 * C_b * δ)) (5 * C_b * δ)) := by
            ext u; simp [abs_le, Pi.le_def, forall_and]
          rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
          change Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) _ = _
          rw [Measure.pi_pi, Fin.prod_univ_two, Real.volume_Icc,
            show 5 * C_b * δ - -(5 * C_b * δ) = 10 * C_b * δ by ring,
            ← ENNReal.ofReal_mul (by positivity), sq]
        exact (measure_mono hsub).trans hvol_Q2.le
      calc volume Bad ≤ volume (⋃ c' ∈ S, Metric.closedBall c' (5 * C_b * δ)) := measure_mono hBad_cov
        _ ≤ ∑ c' ∈ S, volume (Metric.closedBall c' (5 * C_b * δ)) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _c' ∈ S, ENNReal.ofReal ((10 * C_b * δ) ^ 2) := Finset.sum_le_sum fun c' _ ↦ hball_le c'
        _ = (S.card : ℝ≥0∞) * ENNReal.ofReal ((10 * C_b * δ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    -- Step 2b: For each `c ∈ S` (`c ∈ Bad`), find a unit segment `[0, 1]` along `unitDir c` with dense level set!
    have hex_tube : ∀ c : E 2, c ∈ Bad → ∃ p : E 3,
        ENNReal.ofReal (t ^ κ / (4 * (N_seg : ℝ))) ≤
          volume {s ∈ Icc (0 : ℝ) 1 | M_tr * t ^ κ / (4 * (N_seg : ℝ)) ≤ |hBand ν_h t (p + s • unitDir c)|} := by
      intro c ⟨_, y, hy⟩
      have hbds := line_integral_hBand_bounds hh_m hR₀ hM_tr.le ht0 ht1 hh_nn hh_le hh_int hh_supp y c
      have hS_meas : MeasurableSet {s : ℝ | 2 * R₀ ≤ |s|} :=
        (isClosed_le continuous_const continuous_abs).measurableSet
      -- Core integral on `[-2 R₀, 2 R₀]` is `≥ M_tr * t^κ / 2`:
      have hcore_ge : M_tr * t ^ κ / 2 ≤
          ∫ s in Icc (-(2 * R₀)) (2 * R₀), |hBand ν_h t (orthoBase y c + s • unitDir c)| ∂volume := by
        have htot_split : ∫ s : ℝ, |hBand ν_h t (orthoBase y c + s • unitDir c)| ∂volume =
            (∫ s in {s : ℝ | 2 * R₀ ≤ |s|}, |hBand ν_h t (orthoBase y c + s • unitDir c)| ∂volume) +
            (∫ s in {s : ℝ | 2 * R₀ ≤ |s|}ᶜ, |hBand ν_h t (orthoBase y c + s • unitDir c)| ∂volume) :=
          (integral_add_compl hS_meas hbds.1).symm
        have hsub : {s : ℝ | 2 * R₀ ≤ |s|}ᶜ ⊆ Icc (-(2 * R₀)) (2 * R₀) := fun s hs ↦ by
          simp only [mem_compl_iff, mem_setOf_eq, not_le] at hs; exact abs_le.mp hs.le
        have hmono := setIntegral_mono_set hbds.1.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall hsub)
        have htail_half : C_tail_line * M_tr * t ≤ M_tr * t ^ κ / 2 := by
          have := mul_le_mul_of_nonneg_left hcond_tail hM_tr.le; linarith
        linarith [hbds.2.1]
      -- Cover `[-2 R₀, 2 R₀]` by `N_seg` unit intervals `[-(2 R₀) + j, -(2 R₀) + j + 1]`:
      have hcov_seg : Icc (-(2 * R₀)) (2 * R₀) ⊆
          ⋃ j ∈ Finset.range N_seg, Icc (-(2 * R₀) + (j : ℝ)) (-(2 * R₀) + (j : ℝ) + 1) := by
        intro s ⟨hs1, hs2⟩
        set j0 : ℕ := min (N_seg - 1) (Nat.floor (s + 2 * R₀))
        refine mem_biUnion (x := j0) (Finset.mem_range.mpr (by omega)) ⟨?_, ?_⟩
        · have hle : (j0 : ℝ) ≤ s + 2 * R₀ :=
            (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith))
          linarith
        · rcases le_total (N_seg - 1) (Nat.floor (s + 2 * R₀)) with h | h
          · have hj0 : j0 = N_seg - 1 := min_eq_left h
            have hcast : ((N_seg - 1 : ℕ) : ℝ) + 1 = (N_seg : ℝ) := by
              rw [Nat.cast_sub hN_pos, Nat.cast_one]; ring
            rw [hj0]; linarith
          · have hj0 : j0 = Nat.floor (s + 2 * R₀) := min_eq_right h
            have hlt := Nat.lt_floor_add_one (s + 2 * R₀)
            rw [hj0]; linarith
      have hsum_ge : M_tr * t ^ κ / 2 ≤ ∑ j ∈ Finset.range N_seg,
          ∫ s in Icc (-(2 * R₀) + (j : ℝ)) (-(2 * R₀) + (j : ℝ) + 1),
            |hBand ν_h t (orthoBase y c + s • unitDir c)| ∂volume := by
        have hbi : ∀ s : Finset ℕ,
            ∫⁻ u in ⋃ j ∈ s, Icc (-(2 * R₀) + (j : ℝ)) (-(2 * R₀) + (j : ℝ) + 1),
              ENNReal.ofReal |hBand ν_h t (orthoBase y c + u • unitDir c)| ∂volume ≤
            ∑ j ∈ s, ∫⁻ u in Icc (-(2 * R₀) + (j : ℝ)) (-(2 * R₀) + (j : ℝ) + 1),
              ENNReal.ofReal |hBand ν_h t (orthoBase y c + u • unitDir c)| ∂volume := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
              exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
        have h1 : ENNReal.ofReal (∫ s in Icc (-(2 * R₀)) (2 * R₀),
              |hBand ν_h t (orthoBase y c + s • unitDir c)| ∂volume) ≤
            ENNReal.ofReal (∑ j ∈ Finset.range N_seg,
              ∫ s in Icc (-(2 * R₀) + (j : ℝ)) (-(2 * R₀) + (j : ℝ) + 1),
                |hBand ν_h t (orthoBase y c + s • unitDir c)| ∂volume) := by
          rw [ofReal_integral_eq_lintegral_ofReal hbds.1.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _]
          refine (lintegral_mono_set hcov_seg).trans ((hbi _).trans ?_)
          exact Finset.sum_le_sum fun j _ ↦
            (ofReal_integral_eq_lintegral_ofReal hbds.1.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)).symm.le
        exact hcore_ge.trans ((ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ abs_nonneg _)).mp h1)
      -- Pigeonhole: some `j ∈ range N_seg` has integral `≥ M_tr * (t^κ / (2 * N_seg))`!
      have hex_j : ∃ j ∈ Finset.range N_seg,
          M_tr * (t ^ κ / (2 * (N_seg : ℝ))) ≤
          ∫ s in Icc (-(2 * R₀) + (j : ℝ)) (-(2 * R₀) + (j : ℝ) + 1),
            |hBand ν_h t (orthoBase y c + s • unitDir c)| ∂volume := by
        by_contra hall; push Not at hall
        have hlt : ∑ j ∈ Finset.range N_seg,
            ∫ s in Icc (-(2 * R₀) + (j : ℝ)) (-(2 * R₀) + (j : ℝ) + 1),
              |hBand ν_h t (orthoBase y c + s • unitDir c)| ∂volume <
            ∑ _j ∈ Finset.range N_seg, (M_tr * (t ^ κ / (2 * (N_seg : ℝ)))) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN_pos⟩ hall
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
        have heq : (N_seg : ℝ) * (M_tr * (t ^ κ / (2 * (N_seg : ℝ)))) = M_tr * t ^ κ / 2 := by
          field_simp [(by positivity : (N_seg : ℝ) ≠ 0)]
        linarith
      obtain ⟨j, _, hj⟩ := hex_j
      set a : ℝ := -(2 * R₀) + (j : ℝ)
      refine ⟨orthoBase y c + a • unitDir c, ?_⟩
      -- Shift `s ↦ s + a` and apply `line_integral_dense_level_set`!
      have hshift : ∫ s in Icc (0 : ℝ) 1, |hBand ν_h t ((orthoBase y c + a • unitDir c) + s • unitDir c)| ∂volume =
          ∫ u in Icc a (a + 1), |hBand ν_h t (orthoBase y c + u • unitDir c)| ∂volume := by
        have h1 : ∀ s : ℝ, (orthoBase y c + a • unitDir c) + s • unitDir c = orthoBase y c + (s + a) • unitDir c :=
          fun s ↦ by rw [add_assoc, ← add_smul, add_comm a s]
        simp_rw [h1]
        have hpre : (fun s : ℝ ↦ s + a) ⁻¹' Icc a (a + 1) = Icc (0 : ℝ) 1 := by
          ext s; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [← hpre]
        exact (measurePreserving_add_right volume a).setIntegral_preimage_emb
          (measurableEmbedding_addRight a) (fun u ↦ |hBand ν_h t (orthoBase y c + u • unitDir c)|) (Icc a (a + 1))
      have hα_le1 : t ^ κ / (2 * (N_seg : ℝ)) ≤ 1 := by
        have htk : t ^ κ ≤ 1 := Real.rpow_le_one ht0.le ht1 hκ0.le
        rw [div_le_one (by positivity)]; linarith
      have hdens := line_integral_dense_level_set
        (f := fun s : ℝ ↦ hBand ν_h t ((orthoBase y c + a • unitDir c) + s • unitDir c))
        ((continuous_gMoll ν_h (by positivity)).sub (continuous_gMoll ν_h ht0) |>.comp (by fun_prop)).measurable
        hM_tr (by positivity) hα_le1
        (fun s _ ↦ abs_hBand_le hh_m hM_tr.le ht0 hh_nn hh_le hh_int _)
        (hshift.symm ▸ hj)
      have heq1 : t ^ κ / (2 * (N_seg : ℝ)) / 2 = t ^ κ / (4 * (N_seg : ℝ)) := by ring
      have heq2 : M_tr * (t ^ κ / (2 * (N_seg : ℝ))) / 2 = M_tr * t ^ κ / (4 * (N_seg : ℝ)) := by ring
      simpa only [heq1, heq2] using hdens
    -- Step 2c: Build the `Finset` of tubes `𝒯` from `S` (injective because `S` is `5*δ`-separated and `δ ≤ 1/(4 C_b)`!):
    choose pBad hpBad using fun c : {c : E 2 // c ∈ S} ↦ hex_tube c.1 (hS_bad c.2)
    let pOfC : E 2 → E 3 := fun c ↦ if h : c ∈ S then pBad ⟨c, h⟩ else 0
    have hinj_tube : Set.InjOn (fun c : E 2 ↦ deltaTube δ (pOfC c) (unitDir c)) (↑S : Set (E 2)) := by
      intro c₁ hc₁ c₂ hc₂ hTeq
      by_contra hne
      have hsep := hS_sep c₁ hc₁ c₂ hc₂ hne
      have hTeq' : deltaTube δ (pOfC c₁) (unitDir c₁) = deltaTube δ (pOfC c₂) (unitDir c₂) := hTeq
      have hp1_mem : pOfC c₁ ∈ deltaTube δ (pOfC c₂) (unitDir c₂) := by
        rw [← hTeq', deltaTube, Metric.mem_thickening_iff]
        exact ⟨pOfC c₁, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, by simp [hδ_pos]⟩
      have hp1v_mem : pOfC c₁ + unitDir c₁ ∈ deltaTube δ (pOfC c₂) (unitDir c₂) := by
        rw [← hTeq', deltaTube, Metric.mem_thickening_iff]
        exact ⟨pOfC c₁ + (1 : ℝ) • unitDir c₁, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by simp [hδ_pos]⟩
      rw [deltaTube, Metric.mem_thickening_iff] at hp1_mem hp1v_mem
      obtain ⟨_, ⟨t₀', ht₀', rfl⟩, hd0⟩ := hp1_mem
      obtain ⟨_, ⟨t₁', ht₁', rfl⟩, hd1⟩ := hp1v_mem
      rw [dist_eq_norm] at hd0 hd1
      have hdiff_v : ‖unitDir c₁ - (t₁' - t₀') • unitDir c₂‖ < 2 * δ := by
        have hEq : unitDir c₁ - (t₁' - t₀') • unitDir c₂ =
            ((pOfC c₁ + unitDir c₁) - (pOfC c₂ + t₁' • unitDir c₂)) - (pOfC c₁ - (pOfC c₂ + t₀' • unitDir c₂)) := by
          rw [sub_smul]; abel
        rw [hEq]; exact (norm_sub_le _ _).trans_lt (by linarith)
      -- Since `(unitDir c₁) 0 ≥ (1 + 2 b²)^{-1/2} ≥ 1/C_b > 2 δ` and `(unitDir c₂) 0 > 0`, `t₁' - t₀' > 0`!
      have hv10 : 1 / C_b ≤ (unitDir c₁) 0 := by
        have hsq : 1 + ‖c₁‖ ^ 2 ≤ 1 + 2 * b ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h0 : ‖c₁ 0‖ ^ 2 ≤ b ^ 2 := by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hS_bad hc₁).1 0) 2
          have h1 : ‖c₁ 1‖ ^ 2 ≤ b ^ 2 := by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hS_bad hc₁).1 1) 2
          linarith
        have hrt : Real.sqrt (1 + ‖c₁‖ ^ 2) ≤ C_b := by
          calc Real.sqrt (1 + ‖c₁‖ ^ 2) ≤ Real.sqrt (1 + 2 * b ^ 2) := Real.sqrt_le_sqrt hsq
            _ ≤ 1 + 2 * b ^ 2 := by
                have h1 : (1 : ℝ) ≤ 1 + 2 * b ^ 2 := by linarith [sq_nonneg b]
                exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
            _ ≤ C_b := by dsimp [C_b]; linarith [sq_nonneg b]
        simp only [unitDir, PiLp.smul_apply, Fin.cases_zero, smul_eq_mul, mul_one]
        rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hrt
      have hv20_pos : 0 < (unitDir c₂) 0 := by
        simp only [unitDir, PiLp.smul_apply, Fin.cases_zero, smul_eq_mul, mul_one]
        exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      have hcoord0 : |(unitDir c₁) 0 - (t₁' - t₀') * (unitDir c₂) 0| < 2 * δ := by
        have hle := PiLp.norm_apply_le (unitDir c₁ - (t₁' - t₀') • unitDir c₂) 0
        simpa [PiLp.sub_apply, PiLp.smul_apply] using hle.trans_lt hdiff_v
      have ht_pos : 0 < t₁' - t₀' := by
        by_contra hle0; push Not at hle0
        have hge : 1 / C_b ≤ (unitDir c₁) 0 - (t₁' - t₀') * (unitDir c₂) 0 := by nlinarith
        have h2δ : 2 * δ < 1 / C_b := by
          have : δ ≤ 1 / (4 * C_b) := hcond_Cb
          have hpos : 0 < 1 / C_b := by positivity
          linarith [show 1 / (4 * C_b) = (1 / C_b) / 4 by ring]
        linarith [le_abs_self ((unitDir c₁) 0 - (t₁' - t₀') * (unitDir c₂) 0)]
      have hlam_ge : 1 - 2 * δ < t₁' - t₀' := by
        have h1 : |1 - (t₁' - t₀')| < 2 * δ := by
          have h2 := abs_norm_sub_norm_le (unitDir c₁) ((t₁' - t₀') • unitDir c₂)
          rw [norm_unitDir, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_unitDir, mul_one] at h2
          exact h2.trans_lt hdiff_v
        linarith [(abs_lt.mp h1).2]
      have hlam_le1 : t₁' - t₀' ≤ 1 := by linarith [ht₁'.2, ht₀'.1]
      have hv12 : ‖unitDir c₁ - unitDir c₂‖ < 4 * δ := by
        have hEq : unitDir c₁ - unitDir c₂ = (unitDir c₁ - (t₁' - t₀') • unitDir c₂) + (t₁' - t₀' - 1) • unitDir c₂ := by
          rw [sub_smul, sub_smul, sub_smul, one_smul]; abel
        rw [hEq]
        calc ‖(unitDir c₁ - (t₁' - t₀') • unitDir c₂) + (t₁' - t₀' - 1) • unitDir c₂‖
            ≤ ‖unitDir c₁ - (t₁' - t₀') • unitDir c₂‖ + ‖(t₁' - t₀' - 1) • unitDir c₂‖ := norm_add_le _ _
          _ = ‖unitDir c₁ - (t₁' - t₀') • unitDir c₂‖ + (1 - (t₁' - t₀')) := by
              rw [norm_smul, Real.norm_eq_abs, norm_unitDir, mul_one, abs_of_nonpos (by linarith)]; ring
          _ < 2 * δ + 2 * δ := by linarith
          _ = 4 * δ := by ring
      linarith
    -- Build `𝒯`, `pOf`, `vOf`, `Y`, and apply `gwz_dir_separated`!
    let tubeOf : E 2 → Set (E 3) := fun c ↦ deltaTube δ (pOfC c) (unitDir c)
    let 𝒯 : Finset (Set (E 3)) := S.image tubeOf
    have h𝒯_card : 𝒯.card = S.card := Finset.card_image_of_injOn hinj_tube
    let cOf : Set (E 3) → E 2 := fun T ↦ if h : ∃ c ∈ S, tubeOf c = T then h.choose else 0
    have hcOf_spec : ∀ T ∈ 𝒯, cOf T ∈ S ∧ tubeOf (cOf T) = T := by
      intro T hT
      have hex : ∃ c ∈ S, tubeOf c = T := Finset.mem_image.mp hT
      simpa [cOf, dif_pos hex] using hex.choose_spec
    let pOf : Set (E 3) → E 3 := fun T ↦ pOfC (cOf T)
    let vOf : Set (E 3) → E 3 := fun T ↦ unitDir (cOf T)
    let Y : Set (E 3) → Set (E 3) := fun T ↦
      {w ∈ T | M_tr * t ^ κ / (8 * (N_seg : ℝ)) ≤ |hBand ν_h t w|}
    have hTube : ∀ T ∈ 𝒯, ‖vOf T‖ = 1 ∧ T = deltaTube δ (pOf T) (vOf T) := fun T hT ↦
      ⟨norm_unitDir _, (hcOf_spec T hT).2.symm⟩
    have hSep : ∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → δ ≤ ‖vOf T₁ - vOf T₂‖ := by
      intro T₁ hT₁ T₂ hT₂ hne
      have hne_c : cOf T₁ ≠ cOf T₂ := fun hEq ↦ hne ((hcOf_spec T₁ hT₁).2.symm.trans (hEq ▸ (hcOf_spec T₂ hT₂).2))
      have h5 := hS_sep (cOf T₁) (hcOf_spec T₁ hT₁).1 (cOf T₂) (hcOf_spec T₂ hT₂).1 hne_c
      linarith
    have hShad : IsTubeShading 𝒯 Y := fun T hT ↦
      ⟨((by rw [(hTube T hT).2]; exact Metric.isOpen_thickening.measurableSet : MeasurableSet T).inter
        (isClosed_le continuous_const ((continuous_gMoll ν_h (by positivity)).sub (continuous_gMoll ν_h ht0)).abs).measurableSet),
       fun _ hw ↦ hw.1⟩
    have hDens : ShadingDensityGe 𝒯 Y (δ ^ η) := by
      unfold ShadingDensityGe
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun T hT ↦ ?_
      set c := cOf T
      have hcS : c ∈ S := (hcOf_spec T hT).1
      have hTeq : T = deltaTube δ (pOfC c) (unitDir c) := (hcOf_spec T hT).2.symm
      let Lset : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | M_tr * t ^ κ / (4 * (N_seg : ℝ)) ≤ |hBand ν_h t (pOfC c + s • unitDir c)|}
      have hL_meas : MeasurableSet Lset :=
        measurableSet_Icc.inter (isClosed_le continuous_const
          (((continuous_gMoll ν_h (by positivity)).sub (continuous_gMoll ν_h ht0)).comp (by fun_prop)).abs).measurableSet
      have hL_vol : ENNReal.ofReal (t ^ κ / (4 * (N_seg : ℝ))) ≤ (volume : Measure ℝ) Lset := by
        simpa [pOfC, dif_pos hcS, Lset] using hpBad ⟨c, hcS⟩
      -- Every `w ∈ T` within `δ` of `pOfC c + s • unitDir c` (`s ∈ Lset`) lies in `Y T` by `gradient_thickening_lower`!
      have hsub_Y : {w ∈ deltaTube δ (pOfC c) (unitDir c) | ∃ s ∈ Lset, ‖w - (pOfC c + s • unitDir c)‖ ≤ δ} ⊆ Y T := by
        rintro w ⟨hwT, s, hsL, hdist⟩
        refine ⟨hTeq.symm ▸ hwT, ?_⟩
        have hlip := hBand_lipschitz hh_m hM_tr.le ht0 hh_nn hh_le hh_int
        have hstep := gradient_thickening_lower (h := hBand ν_h t) (L := 18 * M_tr / t)
          (c₀ := 1 / (4 * (N_seg : ℝ))) (M := M_tr) (t := t) (κ := κ) (δ := δ)
          (fun a b ↦ hlip b a)
          (by linarith [hsL.2, show 1 / (4 * (N_seg : ℝ)) * M_tr * t ^ κ = M_tr * t ^ κ / (4 * (N_seg : ℝ)) by ring])
          hdist (by positivity) (by
            have hEq : (18 * M_tr / t) * (c_lip * t ^ (1 + κ)) = (1 / (8 * (N_seg : ℝ))) * M_tr * t ^ κ := by
              rw [Real.rpow_add ht0, Real.rpow_one]; dsimp [c_lip]; field_simp [ht0.ne', (by positivity : (N_seg : ℝ) ≠ 0)]; ring
            linarith [show 1 / (4 * (N_seg : ℝ)) / 2 * M_tr * t ^ κ = 1 / (8 * (N_seg : ℝ)) * M_tr * t ^ κ by ring])
        linarith [show 1 / (4 * (N_seg : ℝ)) / 2 * M_tr * t ^ κ = M_tr * t ^ κ / (8 * (N_seg : ℝ)) by ring]
      have hYT_ge : ENNReal.ofReal (t ^ κ / (16 * (N_seg : ℝ)) * δ ^ 2) ≤ (volume : Measure (E 3)) (Y T) := by
        calc ENNReal.ofReal (t ^ κ / (16 * (N_seg : ℝ)) * δ ^ 2)
            = ENNReal.ofReal (t ^ κ / (4 * (N_seg : ℝ))) * ENNReal.ofReal (δ ^ 2 / 4) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          _ ≤ (volume : Measure ℝ) Lset * ENNReal.ofReal (δ ^ 2 / 4) := mul_le_mul' hL_vol le_rfl
          _ ≤ volume {w ∈ deltaTube δ (pOfC c) (unitDir c) | ∃ s ∈ Lset, ‖w - (pOfC c + s • unitDir c)‖ ≤ δ} :=
              volume_thickened_1d_ge hδ_pos (norm_unitDir c) hL_meas fun _ h ↦ h.1
          _ ≤ volume (Y T) := measure_mono hsub_Y
      have hT_le : volume T ≤ ENNReal.ofReal (24 * δ ^ 2) := by
        rw [hTeq]; exact volume_deltaTube_le hδ_pos hδ_le1 (norm_unitDir c)
      have hT_fin : volume T ≠ ⊤ := (hT_le.trans_lt ENNReal.ofReal_lt_top).ne
      have hYT_fin : volume (Y T) ≠ ⊤ := ((measure_mono (hShad T hT).2).trans_lt (hT_le.trans_lt ENNReal.ofReal_lt_top)).ne
      have hYT_real : t ^ κ / (16 * (N_seg : ℝ)) * δ ^ 2 ≤ (volume (Y T)).toReal := by
        have h := ENNReal.toReal_mono hYT_fin hYT_ge
        rwa [ENNReal.toReal_ofReal (by positivity)] at h
      have hT_real : (volume T).toReal ≤ 24 * δ ^ 2 := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT_le
        rwa [ENNReal.toReal_ofReal (by positivity)] at h
      calc δ ^ η * (volume T).toReal
          ≤ (t ^ κ / (384 * (N_seg : ℝ))) * (24 * δ ^ 2) :=
            mul_le_mul hcond_η hT_real ENNReal.toReal_nonneg (by positivity)
        _ = t ^ κ / (16 * (N_seg : ℝ)) * δ ^ 2 := by ring
        _ ≤ (volume (Y T)).toReal := hYT_real
    have hgwz_res := hgwz δ hδ_pos hcond_δ₀ 𝒯 pOf vOf Y hTube hSep hShad hDens
    -- Lower bound `∑ T ∈ 𝒯, (volume T).toReal ≥ S.card * δ²`:
    have hsum_T_ge : (S.card : ℝ) * δ ^ 2 ≤ ∑ T ∈ 𝒯, (volume T).toReal := by
      have h1 : ∀ T ∈ 𝒯, δ ^ 2 ≤ (volume T).toReal := fun T hT ↦ by
        have hle := volume_deltaTube_ge hδ_pos (p := pOf T) (hTube T hT).1
        rw [← (hTube T hT).2] at hle
        have hT_fin : volume T ≠ ⊤ := by
          have hle2 : volume T ≤ ENNReal.ofReal (24 * δ ^ 2) := by
            rw [(hTube T hT).2]; exact volume_deltaTube_le hδ_pos hδ_le1 (hTube T hT).1
          exact (hle2.trans_lt ENNReal.ofReal_lt_top).ne
        have h2 := ENNReal.toReal_mono hT_fin hle
        rwa [ENNReal.toReal_ofReal (sq_nonneg δ)] at h2
      calc (S.card : ℝ) * δ ^ 2 = (𝒯.card : ℝ) * δ ^ 2 := by rw [h𝒯_card]
        _ = ∑ _T ∈ 𝒯, δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ 𝒯, (volume T).toReal := Finset.sum_le_sum h1
    -- Markov bound on `volume (shadedUnion 𝒯 Y)` against `∫⁻ x, ofReal ((hBand ν_h t x)²)`:
    have hmarkov : ENNReal.ofReal ((M_tr * t ^ κ / (8 * (N_seg : ℝ))) ^ 2) * volume (shadedUnion 𝒯 Y) ≤
        ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := by
      have hU_meas : MeasurableSet (shadedUnion 𝒯 Y) :=
        Finset.measurableSet_biUnion 𝒯 fun T hT ↦ (hShad T hT).1
      calc ENNReal.ofReal ((M_tr * t ^ κ / (8 * (N_seg : ℝ))) ^ 2) * volume (shadedUnion 𝒯 Y)
          = ∫⁻ _x in shadedUnion 𝒯 Y, ENNReal.ofReal ((M_tr * t ^ κ / (8 * (N_seg : ℝ))) ^ 2) ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in shadedUnion 𝒯 Y, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := by
            refine setLIntegral_mono' hU_meas fun w hw ↦ ENNReal.ofReal_le_ofReal ?_
            obtain ⟨T, _, hwY⟩ := mem_iUnion₂.mp hw
            rw [← sq_abs (hBand ν_h t w)]
            exact pow_le_pow_left₀ (by positivity) hwY.2 2
        _ ≤ ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := setLIntegral_le_lintegral _ _
    have hU_fin : volume (shadedUnion 𝒯 Y) ≠ ⊤ := by
      have hle : volume (shadedUnion 𝒯 Y) ≤ ∑ T ∈ 𝒯, volume T :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun T hT ↦ measure_mono (hShad T hT).2)
      refine (hle.trans_lt (ENNReal.sum_lt_top.mpr fun T hT ↦ ?_)).ne
      rw [(hTube T hT).2]
      exact (volume_deltaTube_le hδ_pos hδ_le1 (hTube T hT).1).trans_lt ENNReal.ofReal_lt_top
    -- Combine `hvol_Bad_card`, `hsum_T_ge`, `hgwz_res`, `hmarkov`!
    have hvol_Bad_le : ENNReal.ofReal (C_line * M_tr) * volume Bad ≤
        ENNReal.ofReal (C_gwz * M_tr⁻¹ * t ^ (κ - γ)) *
          ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := by
      have hcard_le_U : ENNReal.ofReal (δ ^ (γ / 4) * ((S.card : ℝ) * δ ^ 2)) ≤ volume (shadedUnion 𝒯 Y) := by
        rw [← ENNReal.ofReal_toReal hU_fin]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hsum_T_ge (by positivity)).trans hgwz_res)
      have hcoef_le : C_line * M_tr * (10 * C_b * δ) ^ 2 *
            (δ ^ (γ / 4) * δ ^ 2)⁻¹ * ((M_tr * t ^ κ / (8 * (N_seg : ℝ))) ^ 2)⁻¹ ≤
          C_gwz * M_tr⁻¹ * t ^ (κ - γ) := by
        have hδ_cancel : (10 * C_b * δ) ^ 2 * (δ ^ (γ / 4) * δ ^ 2)⁻¹ = (10 * C_b) ^ 2 * δ ^ (-(γ / 4)) := by
          rw [Real.rpow_neg hδ_pos.le]; field_simp [hδ_pos.ne']
        have hM_cancel : M_tr * ((M_tr * t ^ κ / (8 * (N_seg : ℝ))) ^ 2)⁻¹ =
            (8 * (N_seg : ℝ)) ^ 2 * M_tr⁻¹ * (t ^ (2 * κ))⁻¹ := by
          have htk2 : (t ^ κ) ^ 2 = t ^ (2 * κ) := by
            rw [← Real.rpow_natCast (t ^ κ) 2, ← Real.rpow_mul ht0.le, Nat.cast_ofNat, mul_comm]
          rw [div_pow, mul_pow, htk2]
          field_simp [hM_tr.ne', (Real.rpow_pos_of_pos ht0 (2 * κ)).ne', (by positivity : (N_seg : ℝ) ≠ 0)]
        have hδ_exp : δ ^ (-(γ / 4)) * (t ^ (2 * κ))⁻¹ =
            c_lip ^ (-(γ / 4)) * t ^ (-((1 + κ) * (γ / 4) + 2 * κ)) := by
          dsimp [δ]
          rw [Real.mul_rpow hc_lip.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le,
            ← Real.rpow_neg ht0.le, mul_assoc, ← Real.rpow_add ht0]
          congr 2; ring
        have hexp_ge : κ - γ ≤ -((1 + κ) * (γ / 4) + 2 * κ) := by
          have : κ ≤ γ / 20 := min_le_left _ _
          nlinarith
        have ht_mono : t ^ (-((1 + κ) * (γ / 4) + 2 * κ)) ≤ t ^ (κ - γ) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp_ge
        have hC_ge : C_gwz_main ≤ C_gwz := (le_max_right _ _).trans (le_max_left _ _)
        calc C_line * M_tr * (10 * C_b * δ) ^ 2 *
              (δ ^ (γ / 4) * δ ^ 2)⁻¹ * ((M_tr * t ^ κ / (8 * (N_seg : ℝ))) ^ 2)⁻¹
            = C_line * ((10 * C_b * δ) ^ 2 * (δ ^ (γ / 4) * δ ^ 2)⁻¹) *
                (M_tr * ((M_tr * t ^ κ / (8 * (N_seg : ℝ))) ^ 2)⁻¹) := by ring
          _ = C_line * ((10 * C_b) ^ 2 * δ ^ (-(γ / 4))) *
                ((8 * (N_seg : ℝ)) ^ 2 * M_tr⁻¹ * (t ^ (2 * κ))⁻¹) := by rw [hδ_cancel, hM_cancel]
          _ = C_line * (10 * C_b) ^ 2 * (8 * (N_seg : ℝ)) ^ 2 * M_tr⁻¹ *
                (δ ^ (-(γ / 4)) * (t ^ (2 * κ))⁻¹) := by ring
          _ = C_gwz_main * M_tr⁻¹ * t ^ (-((1 + κ) * (γ / 4) + 2 * κ)) := by
                rw [hδ_exp]; dsimp [C_gwz_main]; ring
          _ ≤ C_gwz * M_tr⁻¹ * t ^ (κ - γ) := by gcongr
      -- Assemble in `ℝ≥0∞`:
      set A : ℝ := δ ^ (γ / 4) * δ ^ 2
      set B : ℝ := (M_tr * t ^ κ / (8 * (N_seg : ℝ))) ^ 2
      have hA : 0 < A := by positivity
      have hB : 0 < B := by positivity
      have hS_enn : (S.card : ℝ≥0∞) ≤ ENNReal.ofReal A⁻¹ * volume (shadedUnion 𝒯 Y) := by
        have h1 : ENNReal.ofReal (A * (S.card : ℝ)) ≤ volume (shadedUnion 𝒯 Y) := by
          have hrew : A * (S.card : ℝ) = δ ^ (γ / 4) * ((S.card : ℝ) * δ ^ 2) := by dsimp [A]; ring
          rwa [hrew]
        rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_natCast] at h1
        calc (S.card : ℝ≥0∞) = (ENNReal.ofReal A⁻¹ * ENNReal.ofReal A) * (S.card : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal A⁻¹ * (ENNReal.ofReal A * (S.card : ℝ≥0∞)) := by rw [mul_assoc]
          _ ≤ ENNReal.ofReal A⁻¹ * volume (shadedUnion 𝒯 Y) := mul_le_mul' le_rfl h1
      have hU_enn : volume (shadedUnion 𝒯 Y) ≤ ENNReal.ofReal B⁻¹ * ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := by
        calc volume (shadedUnion 𝒯 Y) = (ENNReal.ofReal B⁻¹ * ENNReal.ofReal B) * volume (shadedUnion 𝒯 Y) := by
              rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hB.ne', ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal B⁻¹ * (ENNReal.ofReal B * volume (shadedUnion 𝒯 Y)) := by rw [mul_assoc]
          _ ≤ ENNReal.ofReal B⁻¹ * ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := mul_le_mul' le_rfl hmarkov
      calc ENNReal.ofReal (C_line * M_tr) * volume Bad
          ≤ ENNReal.ofReal (C_line * M_tr) * ((S.card : ℝ≥0∞) * ENNReal.ofReal ((10 * C_b * δ) ^ 2)) :=
            mul_le_mul' le_rfl hvol_Bad_card
        _ = ENNReal.ofReal (C_line * M_tr * (10 * C_b * δ) ^ 2) * (S.card : ℝ≥0∞) := by
            rw [mul_comm (S.card : ℝ≥0∞), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (C_line * M_tr * (10 * C_b * δ) ^ 2) *
              (ENNReal.ofReal A⁻¹ * (ENNReal.ofReal B⁻¹ * ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume)) :=
            mul_le_mul' le_rfl (hS_enn.trans (mul_le_mul' le_rfl hU_enn))
        _ = ENNReal.ofReal (C_line * M_tr * (10 * C_b * δ) ^ 2 * A⁻¹ * B⁻¹) *
              ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (C_gwz * M_tr⁻¹ * t ^ (κ - γ)) *
              ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef_le) le_rfl
    -- Step 2d: Split `∫⁻ c in box2` into `box2 \ U_cov` and `U_cov` where `U_cov := ⋃ c' ∈ S, closedBall c' (5 C_b δ)` is measurable!
    let U_cov : Set (E 2) := ⋃ c' ∈ S, Metric.closedBall c' (5 * C_b * δ)
    have hU_cov_meas : MeasurableSet U_cov :=
      Finset.measurableSet_biUnion S fun _ _ ↦ Metric.isClosed_closedBall.measurableSet
    have hU_cov_vol : (volume : Measure (E 2)) U_cov ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal ((10 * C_b * δ) ^ 2) := by
      have hball_le : ∀ c' : E 2, volume (Metric.closedBall c' (5 * C_b * δ)) ≤ ENNReal.ofReal ((10 * C_b * δ) ^ 2) := by
        intro c'
        let Q2 : Set (E 2) := {w : E 2 | ∀ i : Fin 2, |w i - c' i| ≤ 5 * C_b * δ}
        have hsub : Metric.closedBall c' (5 * C_b * δ) ⊆ Q2 := fun w hw i ↦ by
          simp only [Metric.mem_closedBall, dist_eq_norm] at hw
          exact (PiLp.norm_apply_le (w - c') i).trans hw
        have hvol_Q2 : volume Q2 = ENNReal.ofReal ((10 * C_b * δ) ^ 2) := by
          have hshift : Q2 = (fun w ↦ -c' + w) ⁻¹' {u : E 2 | ∀ i : Fin 2, |u i| ≤ 5 * C_b * δ} := by
            ext w; simp [Q2, sub_eq_add_neg, add_comm]
          rw [hshift, MeasureTheory.measure_preimage_add]
          have hmp := PiLp.volume_preserving_ofLp (Fin 2)
          have hpre : {u : E 2 | ∀ i : Fin 2, |u i| ≤ 5 * C_b * δ} =
              WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 2 ↦ Icc (-(5 * C_b * δ)) (5 * C_b * δ)) := by
            ext u; simp [abs_le, Pi.le_def, forall_and]
          rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
          change Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) _ = _
          rw [Measure.pi_pi, Fin.prod_univ_two, Real.volume_Icc,
            show 5 * C_b * δ - -(5 * C_b * δ) = 10 * C_b * δ by ring,
            ← ENNReal.ofReal_mul (by positivity), sq]
        exact (measure_mono hsub).trans hvol_Q2.le
      calc volume U_cov ≤ ∑ c' ∈ S, volume (Metric.closedBall c' (5 * C_b * δ)) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _c' ∈ S, ENNReal.ofReal ((10 * C_b * δ) ^ 2) := Finset.sum_le_sum fun c' _ ↦ hball_le c'
        _ = (S.card : ℝ≥0∞) * ENNReal.ofReal ((10 * C_b * δ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hvol_U_cov_le : ENNReal.ofReal (C_line * M_tr) * volume U_cov ≤
        ENNReal.ofReal (C_gwz * M_tr⁻¹ * t ^ (κ - γ)) *
          ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := by
      have hcard_le_U : ENNReal.ofReal (δ ^ (γ / 4) * ((S.card : ℝ) * δ ^ 2)) ≤ volume (shadedUnion 𝒯 Y) := by
        rw [← ENNReal.ofReal_toReal hU_fin]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hsum_T_ge (by positivity)).trans hgwz_res)
      set A : ℝ := δ ^ (γ / 4) * δ ^ 2
      set B : ℝ := (M_tr * t ^ κ / (8 * (N_seg : ℝ))) ^ 2
      have hA : 0 < A := by positivity
      have hB : 0 < B := by positivity
      have hS_enn : (S.card : ℝ≥0∞) ≤ ENNReal.ofReal A⁻¹ * volume (shadedUnion 𝒯 Y) := by
        have h1 : ENNReal.ofReal (A * (S.card : ℝ)) ≤ volume (shadedUnion 𝒯 Y) := by
          have hrew : A * (S.card : ℝ) = δ ^ (γ / 4) * ((S.card : ℝ) * δ ^ 2) := by dsimp [A]; ring
          rwa [hrew]
        rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_natCast] at h1
        calc (S.card : ℝ≥0∞) = (ENNReal.ofReal A⁻¹ * ENNReal.ofReal A) * (S.card : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal A⁻¹ * (ENNReal.ofReal A * (S.card : ℝ≥0∞)) := by rw [mul_assoc]
          _ ≤ ENNReal.ofReal A⁻¹ * volume (shadedUnion 𝒯 Y) := mul_le_mul' le_rfl h1
      have hU_enn : volume (shadedUnion 𝒯 Y) ≤ ENNReal.ofReal B⁻¹ * ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := by
        calc volume (shadedUnion 𝒯 Y) = (ENNReal.ofReal B⁻¹ * ENNReal.ofReal B) * volume (shadedUnion 𝒯 Y) := by
              rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hB.ne', ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal B⁻¹ * (ENNReal.ofReal B * volume (shadedUnion 𝒯 Y)) := by rw [mul_assoc]
          _ ≤ ENNReal.ofReal B⁻¹ * ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := mul_le_mul' le_rfl hmarkov
      have hcoef_le : C_line * M_tr * (10 * C_b * δ) ^ 2 * A⁻¹ * B⁻¹ ≤ C_gwz * M_tr⁻¹ * t ^ (κ - γ) := by
        have hδ_cancel : (10 * C_b * δ) ^ 2 * A⁻¹ = (10 * C_b) ^ 2 * δ ^ (-(γ / 4)) := by
          dsimp [A]; rw [Real.rpow_neg hδ_pos.le]; field_simp [hδ_pos.ne']
        have hM_cancel : M_tr * B⁻¹ = (8 * (N_seg : ℝ)) ^ 2 * M_tr⁻¹ * (t ^ (2 * κ))⁻¹ := by
          dsimp [B]
          have htk2 : (t ^ κ) ^ 2 = t ^ (2 * κ) := by
            rw [← Real.rpow_natCast (t ^ κ) 2, ← Real.rpow_mul ht0.le, Nat.cast_ofNat, mul_comm]
          rw [div_pow, mul_pow, htk2]
          field_simp [hM_tr.ne', (Real.rpow_pos_of_pos ht0 (2 * κ)).ne', (by positivity : (N_seg : ℝ) ≠ 0)]
        have hδ_exp : δ ^ (-(γ / 4)) * (t ^ (2 * κ))⁻¹ =
            c_lip ^ (-(γ / 4)) * t ^ (-((1 + κ) * (γ / 4) + 2 * κ)) := by
          dsimp [δ]
          rw [Real.mul_rpow hc_lip.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le,
            ← Real.rpow_neg ht0.le, mul_assoc, ← Real.rpow_add ht0]; congr 2; ring
        have hexp_ge : κ - γ ≤ -((1 + κ) * (γ / 4) + 2 * κ) := by
          have : κ ≤ γ / 20 := min_le_left _ _; nlinarith
        have ht_mono : t ^ (-((1 + κ) * (γ / 4) + 2 * κ)) ≤ t ^ (κ - γ) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hexp_ge
        have hC_ge : C_gwz_main ≤ C_gwz := (le_max_right _ _).trans (le_max_left _ _)
        calc C_line * M_tr * (10 * C_b * δ) ^ 2 * A⁻¹ * B⁻¹
            = C_line * ((10 * C_b * δ) ^ 2 * A⁻¹) * (M_tr * B⁻¹) := by ring
          _ = C_line * ((10 * C_b) ^ 2 * δ ^ (-(γ / 4))) *
                ((8 * (N_seg : ℝ)) ^ 2 * M_tr⁻¹ * (t ^ (2 * κ))⁻¹) := by rw [hδ_cancel, hM_cancel]
          _ = C_line * (10 * C_b) ^ 2 * (8 * (N_seg : ℝ)) ^ 2 * M_tr⁻¹ * (δ ^ (-(γ / 4)) * (t ^ (2 * κ))⁻¹) := by ring
          _ = C_gwz_main * M_tr⁻¹ * t ^ (-((1 + κ) * (γ / 4) + 2 * κ)) := by rw [hδ_exp]; dsimp [C_gwz_main]; ring
          _ ≤ C_gwz * M_tr⁻¹ * t ^ (κ - γ) := by gcongr
      calc ENNReal.ofReal (C_line * M_tr) * volume U_cov
          ≤ ENNReal.ofReal (C_line * M_tr) * ((S.card : ℝ≥0∞) * ENNReal.ofReal ((10 * C_b * δ) ^ 2)) :=
            mul_le_mul' le_rfl hU_cov_vol
        _ = ENNReal.ofReal (C_line * M_tr * (10 * C_b * δ) ^ 2) * (S.card : ℝ≥0∞) := by
            rw [mul_comm (S.card : ℝ≥0∞), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (C_line * M_tr * (10 * C_b * δ) ^ 2) *
              (ENNReal.ofReal A⁻¹ * (ENNReal.ofReal B⁻¹ * ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume)) :=
            mul_le_mul' le_rfl (hS_enn.trans (mul_le_mul' le_rfl hU_enn))
        _ = ENNReal.ofReal (C_line * M_tr * (10 * C_b * δ) ^ 2 * A⁻¹ * B⁻¹) *
              ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (C_gwz * M_tr⁻¹ * t ^ (κ - γ)) *
              ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef_le) le_rfl
    have hsplit_box : box2 ⊆ (box2 \ U_cov) ∪ U_cov := fun c hc ↦ by
      by_cases h : c ∈ U_cov; exact Or.inr h; exact Or.inl ⟨hc, h⟩
    calc ∫⁻ c in box2, supFiberL1 c (hBand ν_h t) ∂volume
        ≤ ∫⁻ c in (box2 \ U_cov) ∪ U_cov, supFiberL1 c (hBand ν_h t) ∂volume := lintegral_mono_set hsplit_box
      _ ≤ (∫⁻ c in box2 \ U_cov, supFiberL1 c (hBand ν_h t) ∂volume) +
            (∫⁻ c in U_cov, supFiberL1 c (hBand ν_h t) ∂volume) := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (M_tr * t ^ κ) * volume (box2 \ U_cov) +
            ENNReal.ofReal (C_line * M_tr) * volume U_cov := by
          refine add_le_add ?_ ?_
          · calc ∫⁻ c in box2 \ U_cov, supFiberL1 c (hBand ν_h t) ∂volume
                ≤ ∫⁻ _c in box2 \ U_cov, ENNReal.ofReal (M_tr * t ^ κ) ∂volume :=
                  setLIntegral_mono' (hbox2_meas.diff hU_cov_meas) fun c ⟨hc_box, hc_notU⟩ ↦
                    hgood_sup c ⟨hc_box, fun hcBad ↦ hc_notU (hBad_cov hcBad)⟩
              _ = ENNReal.ofReal (M_tr * t ^ κ) * volume (box2 \ U_cov) := setLIntegral_const _ _
          · calc ∫⁻ c in U_cov, supFiberL1 c (hBand ν_h t) ∂volume
                ≤ ∫⁻ _c in U_cov, ENNReal.ofReal (C_line * M_tr) ∂volume :=
                  lintegral_mono fun c ↦ hsup_le_Cline c
              _ = ENNReal.ofReal (C_line * M_tr) * volume U_cov := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (C_gwz * M_tr * t ^ κ) +
            ENNReal.ofReal (C_gwz * M_tr⁻¹ * t ^ (κ - γ)) *
              ∫⁻ x : E 3, ENNReal.ofReal ((hBand ν_h t x) ^ 2) ∂volume := by
          refine add_le_add ?_ hvol_U_cov_le
          calc ENNReal.ofReal (M_tr * t ^ κ) * volume (box2 \ U_cov)
              ≤ ENNReal.ofReal (M_tr * t ^ κ) * volume box2 := mul_le_mul' le_rfl (measure_mono diff_subset)
            _ = ENNReal.ofReal (V_box2 * M_tr * t ^ κ) := by
                rw [hbox2_vol, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            _ ≤ ENNReal.ofReal (C_gwz * M_tr * t ^ κ) := by
                apply ENNReal.ofReal_le_ofReal
                have hV_le : V_box2 ≤ C_gwz :=
                  (le_add_of_nonneg_right (by positivity : 0 ≤ C_big_t)).trans ((le_max_left _ _).trans (le_max_left _ _))
                gcongr
  · -- Case 1: `t₀ < t ≤ 1`:
    have ht_gt : t₀ < t := not_le.mp ht_small
    calc ∫⁻ c in box2, supFiberL1 c (hBand ν_h t) ∂volume
        ≤ ∫⁻ _c in box2, ENNReal.ofReal (C_line * M_tr) ∂volume := lintegral_mono fun c ↦ hsup_le_Cline c
      _ = ENNReal.ofReal (V_box2 * C_line * M_tr) := by
          rw [setLIntegral_const, hbox2_vol, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (C_gwz * M_tr * t ^ κ) := by
          apply ENNReal.ofReal_le_ofReal
          have hpow : t₀ ^ (-κ) * t ^ κ ≥ 1 := by
            have h1 : t₀ ^ κ ≤ t ^ κ := Real.rpow_le_rpow ht₀_pos.le ht_gt.le hκ0.le
            have h2 : t₀ ^ (-κ) * t₀ ^ κ = 1 := by
              rw [← Real.rpow_add ht₀_pos, neg_add_cancel, Real.rpow_zero]
            nlinarith [Real.rpow_pos_of_pos ht₀_pos (-κ)]
          have hC_ge : C_big_t ≤ C_gwz :=
            (le_add_of_nonneg_left (by positivity : 0 ≤ V_box2)).trans ((le_max_left _ _).trans (le_max_left _ _))
          calc V_box2 * C_line * M_tr
              ≤ V_box2 * C_line * M_tr * (t₀ ^ (-κ) * t ^ κ) := le_mul_of_one_le_right (by positivity) hpow
            _ = C_big_t * M_tr * t ^ κ := by dsimp [C_big_t]; ring
            _ ≤ C_gwz * M_tr * t ^ κ := by gcongr
      _ ≤ _ := le_self_add

/-! ### Part 3: Averaged GWZ Tail Estimate `(2.6)` and Singleton Vanishing of Projected Density -/

/-- **Equation `(2.6)` (`gwz_tail_estimate_26`):**
Integrating `gwz_fiber_sup_bound` over `M ∈ box k' 3 b'` and combining with the Gaussian-band
`L²` bound from `trunc_bounds_24_and_gdiff` yields:
`∫⁻ M in box k' 3 b', ∫⁻ c in box2 b, supFiberL1 c (hBand (ν_h M) t) ≤ ofReal (C_26 * (M_tr + m / M_tr) * t^κ)`. -/
theorem gwz_tail_estimate_26 (hGWZ : GWZShadingEstimate) {k' : ℕ} (hk' : 1 ≤ k')
    {s b b' R₀ C_ball m_max : ℝ} (hs3 : 3 < s) (hs4 : s < 4) (hb : 0 < b) (hb' : 0 < b')
    (hR₀ : 1 ≤ R₀) (hC_ball : 0 < C_ball) (hm_max : 0 < m_max) :
    ∃ κ > (0 : ℝ), κ < (s - 3) / 10 ∧ ∃ C_26 > (0 : ℝ),
      ∀ (μ : Measure (Z (k' + 1) 2)) [IsFiniteMeasure μ]
        (g : Mat k' 3 → E 3 → ℝ),
        Measurable (Function.uncurry g) →
        (∀ M x, 0 ≤ g M x) →
        (∀ M x, x ∉ Metric.closedBall (0 : E 3) R₀ → g M x = 0) →
        (μ univ).toReal ≤ m_max →
        (∀ (i : ℕ) (q : (Fin (k' + 1) → ℤ) × (Fin 2 → ℤ)),
          μ (cube i q) ≤ ENNReal.ofReal (C_ball * ((2 : ℝ)⁻¹ ^ i) ^ s)) →
        (∀ᵐ M ∂(volume.restrict (box k' 3 b')),
          let ν_M := (μ.map (splitZ k')).map (PA M)
          Integrable (fun ξ : E 3 ↦ ‖charFun ν_M ξ‖ ^ 2) volume ∧
          Integrable (g M) volume ∧
          Integrable (fun x : E 3 ↦ (g M x) ^ 2) volume ∧
          (∫ x : E 3, (g M x) ^ 2 ∂volume = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ ξ : E 3, ‖charFun ν_M ξ‖ ^ 2 ∂volume) ∧
          (∀ y : E 3, ∫ x : E 3, (g M (x + y) - g M x) ^ 2 ∂volume =
            (2 * Real.pi) ^ (-(3 : ℝ)) *
              ∫ ξ : E 3, ‖Complex.exp (-((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 *
                ‖charFun ν_M ξ‖ ^ 2 ∂volume)) →
        ∀ (M_tr t : ℝ), 0 < M_tr → 0 < t → t ≤ 1 →
          let ν_h : Mat k' 3 → Measure (E 3) := fun M ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (min (g M x) M_tr))
          ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
            supFiberL1 c (hBand (ν_h M) t) ∂volume ∂volume ≤
          ENNReal.ofReal (C_26 * (M_tr + (μ univ).toReal / M_tr) * t ^ κ) := by
  obtain ⟨C_24, hC_24, htrunc⟩ := trunc_bounds_24_and_gdiff hk' hs3 hs4 hb' hC_ball hm_max
  obtain ⟨κ, hκ0, hκ_lt, C_gwz, hC_gwz, hgwz_pt⟩ :=
    gwz_fiber_sup_bound hGWZ (sub_pos.mpr hs3) (by linarith) hb hR₀
  have hbox_vol : (volume : Measure (Mat k' 3)) (box k' 3 b') = ENNReal.ofReal ((2 * b') ^ (3 * k')) := by
    have h := volume_box_match (k := k') (m := 3) (b := b') hb'.le; simpa [mul_comm] using h
  set V_box : ℝ := (2 * b') ^ (3 * k')
  set C_26 : ℝ := max (V_box * C_gwz) (C_gwz * C_24)
  have hC_26 : 0 < C_26 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨κ, hκ0, hκ_lt, C_26, hC_26, fun μ _ g hg_meas hg_nn hg_supp hm_le hcube_s hae_g M_tr t hM_tr ht0 ht1 ↦ ?_⟩
  intro ν_h
  have hbox_meas : MeasurableSet (box k' 3 b') := by
    have hEq : box k' 3 b' = ⋂ (a : Fin 3) (j : Fin k'), {M : Mat k' 3 | |M a j| ≤ b'} := by ext M; simp [box]
    rw [hEq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_abs.comp (continuous_id.matrix_elem a j)) continuous_const).measurableSet
  have hpt : ∀ M : Mat k' 3,
      ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b}, supFiberL1 c (hBand (ν_h M) t) ∂volume ≤
      ENNReal.ofReal (C_gwz * M_tr * t ^ κ) +
      ENNReal.ofReal (C_gwz * M_tr⁻¹ * t ^ (κ - (s - 3))) *
        ∫⁻ x : E 3, ENNReal.ofReal ((hBand (ν_h M) t x) ^ 2) ∂volume := by
    intro M
    have hgm : Measurable (g M) := hg_meas.comp (measurable_const.prodMk measurable_id)
    exact hgwz_pt t M_tr ht0 ht1 hM_tr (fun x ↦ min (g M x) M_tr) (hgm.min measurable_const)
      (fun x ↦ le_min (hg_nn M x) hM_tr.le) (fun x ↦ min_le_right _ _)
      (fun x hx ↦ by rw [hg_supp M x hx, min_eq_left hM_tr.le])
  have hgdiff := (htrunc μ g hg_meas hg_nn hm_le hcube_s hae_g M_tr hM_tr).2.2 t ht0 ht1
  calc ∫⁻ M in box k' 3 b', ∫⁻ c in {c : E 2 | ∀ i : Fin 2, |c i| ≤ b},
          supFiberL1 c (hBand (ν_h M) t) ∂volume ∂volume
      ≤ ∫⁻ M in box k' 3 b', (ENNReal.ofReal (C_gwz * M_tr * t ^ κ) +
          ENNReal.ofReal (C_gwz * M_tr⁻¹ * t ^ (κ - (s - 3))) *
            ∫⁻ x : E 3, ENNReal.ofReal ((hBand (ν_h M) t x) ^ 2) ∂volume) ∂volume :=
        setLIntegral_mono' hbox_meas fun M _ ↦ hpt M
    _ = ENNReal.ofReal (C_gwz * M_tr * t ^ κ) * volume (box k' 3 b') +
        ENNReal.ofReal (C_gwz * M_tr⁻¹ * t ^ (κ - (s - 3))) *
          ∫⁻ M in box k' 3 b', ∫⁻ x : E 3, ENNReal.ofReal ((hBand (ν_h M) t x) ^ 2) ∂volume ∂volume := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (V_box * C_gwz * M_tr * t ^ κ) +
        ENNReal.ofReal (C_gwz * M_tr⁻¹ * t ^ (κ - (s - 3))) *
          ENNReal.ofReal (C_24 * (μ univ).toReal * t ^ (s - 3)) := by
        refine add_le_add ?_ (mul_le_mul' le_rfl hgdiff)
        rw [hbox_vol, ← ENNReal.ofReal_mul (by positivity)]
        exact le_of_eq (by congr 1; dsimp [V_box]; ring)
    _ ≤ ENNReal.ofReal (C_26 * (M_tr + (μ univ).toReal / M_tr) * t ^ κ) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have ht_cancel : t ^ (κ - (s - 3)) * t ^ (s - 3) = t ^ κ := by
          rw [← Real.rpow_add ht0, sub_add_cancel]
        have h1 : V_box * C_gwz ≤ C_26 := le_max_left _ _
        have h2 : C_gwz * C_24 ≤ C_26 := le_max_right _ _
        calc V_box * C_gwz * M_tr * t ^ κ +
              C_gwz * M_tr⁻¹ * t ^ (κ - (s - 3)) * (C_24 * (μ univ).toReal * t ^ (s - 3))
            = (V_box * C_gwz) * (M_tr * t ^ κ) +
              (C_gwz * C_24) * ((μ univ).toReal / M_tr * (t ^ (κ - (s - 3)) * t ^ (s - 3))) := by
              rw [div_eq_mul_inv]; ring
          _ = (V_box * C_gwz) * (M_tr * t ^ κ) + (C_gwz * C_24) * ((μ univ).toReal / M_tr * t ^ κ) := by rw [ht_cancel]
          _ ≤ C_26 * (M_tr * t ^ κ) + C_26 * ((μ univ).toReal / M_tr * t ^ κ) := by gcongr
          _ = C_26 * (M_tr + (μ univ).toReal / M_tr) * t ^ κ := by ring

end SingletonRect.MatchHelpers
