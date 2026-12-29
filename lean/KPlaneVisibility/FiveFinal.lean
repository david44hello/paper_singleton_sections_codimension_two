-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.CompactRel
public import KPlaneVisibility.StartC
public import KPlaneVisibility.Threshold
public import KPlaneVisibility.LineSelect
public import KPlaneVisibility.PlaneSelect
public import KPlaneVisibility.LineCount
public import KPlaneVisibility.PlaneCount
public import KPlaneVisibility.Selection

/-!
# The contradiction for three-planes in five dimensions (Section 9.7)

The two counts bound both thresholds from below, and the threshold for lines is at most four.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-- A bound for all smaller exponents lies below the threshold. -/
theorem Fib.Often.le {j l : ℕ} {Θ : Type} [MeasurableSpace Θ] {F : Fib j l Θ}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {a c : ℝ} (ho : F.Often σ a)
    (hc : F.Low σ c) : c ≤ a := by
  by_contra hac
  push Not at hac
  obtain ⟨p, hap, hpc⟩ := exists_between hac
  obtain ⟨κ, C, hκ, hP⟩ := hc p hpc
  have hlim : Tendsto (fun i : ℕ ↦ C * (2 : ℝ) ^ (-(i : ℝ) * (κ / 2))) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h1 : Tendsto (fun i : ℕ ↦ ((2 : ℝ) ^ (-(κ / 2))) ^ i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    refine h1.congr fun i ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [mul_zero] at hlim
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨i, hi, hi'⟩ := ((ho p hap (κ / 2) (by linarith)).and_eventually hev).exists
  have h2 := hi.trans (hP i)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℝ) * (κ / 2)) := by positivity
  have hsplit : (2 : ℝ) ^ (-(i : ℝ) * κ) =
      (2 : ℝ) ^ (-(i : ℝ) * (κ / 2)) * (2 : ℝ) ^ (-(i : ℝ) * (κ / 2)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hlt : C * (2 : ℝ) ^ (-(i : ℝ) * κ) < (2 : ℝ) ^ (-(i : ℝ) * (κ / 2)) := by
    rw [hsplit, ← mul_assoc]
    exact mul_lt_of_lt_one_left hpos hi'
  exact absurd h2 (not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt))

/-- The arithmetic of Section 9.7: the two counts give `a₁ > 4`. -/
theorem five_arith {a₁ a₂ D₁ C₁ l₁ D₂ C₂ l₂ ε κ₁ κ₂ d b : ℝ} (hd : d = 4.984 - 1 / 10 ^ 6)
    (hb : b = 1.984 - 1 / 10 ^ 6) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10 ^ 6) (hκ₁ : κ₁ ≤ 1 / 10 ^ 6)
    (hκ₂ : κ₂ ≤ 1 / 10 ^ 6) (h1 : a₁ ≤ 4) (h1' : 348 / 100 ≤ a₁) (h2 : a₂ ≤ 3) (h2' : 29 / 10 ≤ a₂)
    (hD₁ : D₁ ≤ 5 + ε) (hC₁ : C₁ ≤ D₁ * (1 - (d + a₁ - 8) / (2 * d)) + a₁ - 4 + 10 * ε)
    (hl₁ : 3.492 - a₁ + (a₁ + b - 4) / b - 10 * ε ≤ l₁)
    (hL : -κ₁ ≤ 19 * C₁ - 5 * a₁ - 7 * D₁ - 3.492 - (10 - 3.492) * l₁ -
      6 * (3.492 + (a₂ + b - 4) / b))
    (hD₂ : D₂ ≤ 5 + ε) (hC₂ : C₂ ≤ D₂ * (1 - (d + a₂ - 6) / (2 * d)) + a₂ - 3 + 10 * ε)
    (hl₂ : 3.492 - a₂ + (a₂ + b - 4) / b - 10 * ε ≤ l₂)
    (hP : -κ₂ ≤ 12 * C₂ - 3 * a₂ - 4 * l₂ - 5 * 3.492 - 4 * (3.492 + (a₁ + b - 4) / b) +
      (3.492 - 3) * (3.492 - l₂ - b)) : False := by
  subst hd hb
  have e1 : (4.984 - 1 / 10 ^ 6 + a₁ - 8) / (2 * (4.984 - 1 / 10 ^ 6 : ℝ)) =
      (a₁ - 3.016001) * (500000 / 4983999) := by ring
  have e2 : (4.984 - 1 / 10 ^ 6 + a₂ - 6) / (2 * (4.984 - 1 / 10 ^ 6 : ℝ)) =
      (a₂ - 1.016001) * (500000 / 4983999) := by ring
  have e3 : (a₁ + (1.984 - 1 / 10 ^ 6) - 4) / (1.984 - 1 / 10 ^ 6 : ℝ) =
      (a₁ - 2.016001) * (1000000 / 1983999) := by ring
  have e4 : (a₂ + (1.984 - 1 / 10 ^ 6) - 4) / (1.984 - 1 / 10 ^ 6 : ℝ) =
      (a₂ - 2.016001) * (1000000 / 1983999) := by ring
  rw [e1] at hC₁; rw [e2] at hC₂; rw [e3] at hl₁ hP; rw [e4] at hl₂ hL
  have p1 : D₁ * (12 - 19 * ((a₁ - 3.016001) * (500000 / 4983999))) ≤
      5 * (12 - 19 * ((a₁ - 3.016001) * (500000 / 4983999))) + 12 * ε := by
    have h3 : 0 ≤ 12 - 19 * ((a₁ - 3.016001) * (500000 / 4983999)) := by linarith
    have h4 := mul_le_mul_of_nonneg_right hD₁ h3
    have h5 : 0 ≤ ε * (a₁ - 3.016001) := mul_nonneg hε.le (by linarith)
    linarith
  have p2 : D₂ * (1 - (a₂ - 1.016001) * (500000 / 4983999)) ≤
      5 * (1 - (a₂ - 1.016001) * (500000 / 4983999)) + ε := by
    have h3 : 0 ≤ 1 - (a₂ - 1.016001) * (500000 / 4983999) := by linarith
    have h4 := mul_le_mul_of_nonneg_right hD₂ h3
    have h5 : 0 ≤ ε * (a₂ - 1.016001) := mul_nonneg hε.le (by linarith)
    linarith
  have q1 : 0 ≤ 19 * (5 * (1 - (a₁ - 3.016001) * (500000 / 4983999)) + a₁ - 4) - 35 - 5 * a₁ - 3.492 -
      (10 - 3.492) * (3.492 - a₁ + (a₁ - 2.016001) * (1000000 / 1983999)) -
      6 * (3.492 + (a₂ - 2.016001) * (1000000 / 1983999)) + 300 * ε + κ₁ := by
    linarith
  have q2 : 0 ≤ 12 * (5 * (1 - (a₂ - 1.016001) * (500000 / 4983999)) + a₂ - 3) - 3 * a₂ - 5 * 3.492 -
      4.492 * (3.492 - a₂ + (a₂ - 2.016001) * (1000000 / 1983999)) -
      4 * (3.492 + (a₁ - 2.016001) * (1000000 / 1983999)) + 0.492 * (3.492 - 1.983999) +
      300 * ε + κ₂ := by
    linarith
  linarith

theorem five_contradiction {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {C₀ : ℝ} :
    ¬ FiveData K σ (4.984 - 1 / 10 ^ 6) (1.984 - 1 / 10 ^ 6) C₀ := by
  intro hD
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 4.984 - 1 / 10 ^ 6 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1.984 - 1 / 10 ^ 6 := ⟨_, rfl⟩
  rw [← hd, ← hb] at hD
  have hd1 : 498 / 100 ≤ d := by rw [hd]; norm_num
  have hd5 : d ≤ 5 := by rw [hd]; norm_num
  have hb1 : 198 / 100 ≤ b := by rw [hb]; norm_num
  have hb2 : b ≤ 2 := by rw [hb]; norm_num
  obtain ⟨a₁, -, h1, low₁, oft₁⟩ := exists_threshold lineFib_isFib hD
  obtain ⟨a₂, -, h2, low₂, oft₂⟩ := exists_threshold flagFib_isFib hD
  have h1' := oft₁.le (low_of_fib lineFib_isFib hD (line_start hD (by linarith) hd5))
  have h2' := oft₂.le (low_of_fib flagFib_isFib hD (plane_start hD (by linarith) hd5))
  push_cast at h1 h2 h1' h2'
  have h3 : 29 / 10 < a₂ :=
    flag_lower hD hd1 hd5 low₂ oft₂ (by linarith) (by linarith) (plane_start hD (by linarith) hd5)
  have up₁ := fib_upper lineFib_isFib hD (by linarith) hb2 low₁ (by push_cast; linarith) (by linarith)
  have up₂ := fib_upper flagFib_isFib hD (by linarith) hb2 low₂ (by push_cast; linarith) (by linarith)
  obtain ⟨κ₁, hκ₁, count₁⟩ := line_count
  obtain ⟨κ₂, hκ₂, count₂⟩ := plane_count
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (10 ^ 6 * (κ₁ + κ₂)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hs : (κ₁ + κ₂) * ε = 1 / 10 ^ 6 := by rw [hε]; field_simp
  have hs1 : κ₁ * ε ≤ 1 / 10 ^ 6 := by nlinarith
  have hs2 : κ₂ * ε ≤ 1 / 10 ^ 6 := by nlinarith
  have hε1 : ε ≤ 1 / 10 ^ 6 := by nlinarith
  have hb0 : 0 < b := by linarith
  have f1 : (a₁ + b - 4) / b ≤ 1 := by rw [div_le_one hb0]; linarith
  have f1' : 0 ≤ (a₁ + b - 4) / b := div_nonneg (by linarith) hb0.le
  have f2 : (a₂ + b - 4) / b ≤ 1 := by rw [div_le_one hb0]; linarith
  have f2' : 0 ≤ (a₂ + b - 4) / b := div_nonneg (by linarith) hb0.le
  have g1 : 7 / 10 ≤ (a₁ + b - 4) / b := by rw [le_div_iff₀ hb0]; linarith
  have g2 : 4 / 10 ≤ (a₂ + b - 4) / b := by rw [le_div_iff₀ hb0]; linarith
  obtain ⟨R₁, η₁, hR₁, hη₁, hη₁', sel₁⟩ := line_select hD (by linarith) hd5 (by linarith) hb2 low₁ oft₁
    (by linarith) (by linarith) (by linarith) up₂ hε0 (by linarith)
  obtain ⟨h₁, hh₁, cnt₁⟩ := count₁ ε hε0 (by linarith) η₁ hη₁ hη₁' R₁ hR₁
  obtain ⟨D₁, C₁, l₁, s₁, X₁, F₁, G₁, hs₁, data₁, hD₁, hD₁', hC₁, hC₁', hl₁, hl₁'⟩ := sel₁ h₁ hh₁
  obtain ⟨R₂, η₂, hR₂, hη₂, hη₂', sel₂⟩ := plane_select hD (by linarith) hd5 (by linarith) hb2 low₂ oft₂
    (by linarith) (by linarith) (by linarith) up₁ hε0 (by linarith)
  obtain ⟨h₂, hh₂, cnt₂⟩ := count₂ ε hε0 (by linarith) η₂ hη₂ hη₂' R₂ hR₂
  obtain ⟨D₂, C₂, l₂, s₂, X₂, F₂, G₂, hs₂, data₂, hD₂, hD₂', hC₂, hC₂', hl₂, hl₂'⟩ := sel₂ h₂ hh₂
  have c1 : C₁ ≤ 10 := by
    have hf : 0 ≤ (d + a₁ - 8) / (2 * d) := div_nonneg (by linarith) (by linarith)
    have := mul_nonneg (show 0 ≤ D₁ by linarith) hf
    linarith
  have c2 : C₂ ≤ 10 := by
    have hf : 0 ≤ (d + a₂ - 6) / (2 * d) := div_nonneg (by linarith) (by linarith)
    have := mul_nonneg (show 0 ≤ D₂ by linarith) hf
    linarith
  have r1 := cnt₁ a₁ D₁ C₁ l₁ _ s₁ X₁ F₁ G₁ hs₁ (by linarith) (by linarith) (by linarith) (by linarith)
    hC₁ c1 (by linarith) hl₁' (by linarith) (by linarith) data₁
  have r2 := cnt₂ b a₂ C₂ l₂ _ s₂ X₂ F₂ G₂ hs₂ (by linarith) hb2 (by linarith) (by linarith)
    hC₂ c2 (by linarith) hl₂' (by linarith) (by linarith) data₂
  exact five_arith hd hb hε0 hε1 hs1 hs2 (by linarith) (by linarith) (by linarith) h3.le hD₁' hC₁' hl₁ r1
    hD₂' hC₂' hl₂ r2

/-- The bound `3.492` in graph coordinates. -/
theorem five_box {K : Set (Z 3 2)} (hK : IsCompact K) :
    ∀ᵐ A ∂(volume.restrict (box 3 2 1)), dimH (sing A K) ≤ ENNReal.ofReal 3.492 := by
  by_contra hbad
  obtain ⟨σ, hmass, hfrost, hcar, hchart, hpos⟩ :=
    selection (k := 3) (m := 2) hK (s := 3.492) (b := 1) (by norm_num) hbad
  have h0 : avg σ ≠ 0 := by
    intro h0
    have h1 : avg σ univ = 0 := by rw [h0]; rfl
    unfold avg at h1
    rw [Measure.bind_apply MeasurableSet.univ σ.measurable.aemeasurable,
      lintegral_eq_zero_iff (σ.measurable_coe MeasurableSet.univ)] at h1
    have h2 : (volume.restrict (box 3 2 1)) {A | σ A ≠ 0} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp h1)
      intro A hA hA'
      exact hA (Measure.measure_univ_eq_zero.mp hA')
    have h3 : volume {A | σ A ≠ 0} ≤ (volume.restrict (box 3 2 1)) {A | σ A ≠ 0} := by
      refine le_trans (measure_mono ?_) (Measure.le_restrict_apply _ _)
      intro A hA
      exact ⟨hA, by by_contra hb; exact hA (hchart A hb)⟩
    exact absurd (h3.trans h2.le) (not_le.mpr hpos)
  obtain ⟨σ', C, hdata⟩ := exists_fiveData hK ⟨hmass, hfrost, hcar, hchart⟩ h0
    (ε := 1 / 10 ^ 6) (by norm_num) (by norm_num)
  exact five_contradiction hdata

end KPlane
