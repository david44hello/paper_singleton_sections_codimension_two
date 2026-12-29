-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.SecondComp
public import KPlaneVisibility.Entropy
public import KPlaneVisibility.Cells

/-!
# The bound at all scales (9.5)

The second and the third comparison bound the conditional averages of all cubes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {j l : ℕ} {Θ : Type} [MeasurableSpace Θ] {F : Fib j l Θ}
  {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {K : Set (Z 3 2)} {d b C : ℝ}

/-- `C ≥ s + (a+b-4)/b` at all scales. -/
theorem fib_upper (hF : IsFib F) (hD : FiveData K σ d b C) (hb : 19 / 10 ≤ b) (hb2 : b ≤ 2)
    {a : ℝ} (ha : F.Low σ a) (hal : a ≤ (l : ℝ) + 2) (hpos : 4 < a + b) :
    ∀ c < 3.492 + (a + b - 4) / b, PolyExc fun i ↦ F.prob σ fun θ _ z ↦
      (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (F.fib σ θ) z := by
  intro c hc
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (a + b - 4) / b := ⟨_, rfl⟩
  obtain ⟨ε, hε'⟩ : ∃ ε : ℝ, ε = (3.492 + h - c) / 4 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε', hh]; linarith
  have hσ := hD.test.mass_le
  have hchart := hD.test.chart
  have E1 := second_comparison hF hD hb hb2 ha hal hpos hε
  have E2 := entropy hF hD hε
  rw [← hh] at E1
  obtain ⟨c0, -, hc8, hpt⟩ := prob_point hF hchart
  have hT : c0 * avg σ univ < ∞ :=
    ENNReal.mul_lt_top (lt_of_le_of_lt hc8 (by norm_num)) (cells_avg_lt_top hσ)
  refine PolyExc.of_eventually (E1.add E2) hT (fun i ↦ ?_) ?_
  · rw [← hpt univ MeasurableSet.univ]
    exact prob_mono fun θ B z _ ↦ mem_univ z
  have hlim : Tendsto (fun i : ℕ ↦ (6 : ℝ) ^ (3.492 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * (2 * ε))) atTop
      (𝓝 ((6 : ℝ) ^ (3.492 : ℝ) * 0)) := by
    refine Tendsto.const_mul _ ?_
    have h1 : Tendsto (fun i : ℕ ↦ ((2 : ℝ) ^ (-(2 * ε))) ^ i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    refine h1.congr fun i ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hi
  refine le_trans ?_ (prob_or hF hσ ?_)
  · unfold Fib.prob
    refine lintegral_mono fun θ ↦ lintegral_mono fun B ↦ measure_mono_ae ?_
    haveI : IsFiniteMeasure (σ (F.join θ B)) := ⟨lt_of_le_of_lt (hσ _) ENNReal.one_lt_top⟩
    have hq : Measurable (F.quo θ) := hF.quo_meas.comp measurable_prodMk_left
    haveI : IsFiniteMeasure (F.psi σ θ B) := by unfold Fib.psi; infer_instance
    have hpos' : ∀ᵐ z ∂σ (F.join θ B), 0 < cm i (F.psi σ θ B) (F.quo θ z) :=
      ae_of_ae_map hq.aemeasurable (cells_ae_cm_pos (F.psi σ θ B) i)
    filter_upwards [hpos'] with z hz hev
    have hev' : (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (F.fib σ θ) z := hev
    by_contra hno
    have hno' := not_or.mp hno
    have n1 := not_lt.mp hno'.1
    have n2 := not_lt.mp hno'.2
    have hsig : cm i (σ (F.join θ B)) z ≤ (6 : ℝ) ^ (3.492 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * 3.492) := by
      have h0 : (0 : ℝ) < (1 / 2 : ℝ) ^ i := by positivity
      have h1 := (measure_mono (cells_cube_sub i z)).trans (hD.test.frost (F.join θ B) z
        ((((3 : ℕ) : ℝ) + (2 : ℕ) + 1) * (1 / 2 : ℝ) ^ i) (by positivity))
      have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
      refine h2.trans (le_of_eq ?_)
      rw [one_mul, Real.mul_rpow (by positivity) h0.le]
      congr 1
      · norm_num
      · rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_mul (by norm_num)]
    have hs0 : 0 ≤ cm i (σ (F.join θ B)) z := measureReal_nonneg
    have key : cm i (F.fib σ θ) z * cm i (F.psi σ θ B) (F.quo θ z) ≤
        ((2 : ℝ) ^ ((i : ℝ) * ε) * cm i (σ (F.join θ B)) z * (2 : ℝ) ^ (-(i : ℝ) * (h - ε))) *
          cm i (F.psi σ θ B) (F.quo θ z) := by
      refine n2.trans ?_
      have := mul_le_mul_of_nonneg_left n1
        (mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ ((i : ℝ) * ε) by positivity) hs0)
      calc _ = (2 : ℝ) ^ ((i : ℝ) * ε) * cm i (σ (F.join θ B)) z *
            cm i (F.out σ θ) (F.quo θ z) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have hfib := le_of_mul_le_mul_right key hz
    have hbound : cm i (F.fib σ θ) z ≤ (2 : ℝ) ^ (-(i : ℝ) * c) := by
      refine hfib.trans ?_
      calc (2 : ℝ) ^ ((i : ℝ) * ε) * cm i (σ (F.join θ B)) z * (2 : ℝ) ^ (-(i : ℝ) * (h - ε))
          ≤ (2 : ℝ) ^ ((i : ℝ) * ε) * ((6 : ℝ) ^ (3.492 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * 3.492)) *
              (2 : ℝ) ^ (-(i : ℝ) * (h - ε)) := by gcongr
        _ = ((6 : ℝ) ^ (3.492 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * (2 * ε))) * (2 : ℝ) ^ (-(i : ℝ) * c) := by
            have e : (2 : ℝ) ^ ((i : ℝ) * ε) * (2 : ℝ) ^ (-(i : ℝ) * 3.492) *
                (2 : ℝ) ^ (-(i : ℝ) * (h - ε)) =
                (2 : ℝ) ^ (-(i : ℝ) * (2 * ε)) * (2 : ℝ) ^ (-(i : ℝ) * c) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num)]
              congr 1
              rw [hε']; ring
            calc _ = (6 : ℝ) ^ (3.492 : ℝ) * ((2 : ℝ) ^ ((i : ℝ) * ε) * (2 : ℝ) ^ (-(i : ℝ) * 3.492) *
                (2 : ℝ) ^ (-(i : ℝ) * (h - ε))) := by ring
              _ = _ := by rw [e]; ring
        _ ≤ 1 * (2 : ℝ) ^ (-(i : ℝ) * c) := mul_le_mul_of_nonneg_right hi.le (by positivity)
        _ = _ := one_mul _
    exact absurd hev' (not_lt.mpr hbound)
  · have hq : Measurable fun p : (Θ × Mat l 2) × Z 3 2 ↦ F.quo p.1.1 p.2 :=
      hF.quo_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact measurableSet_lt (((measurable_cm_psi hF hσ i).comp (measurable_fst.prodMk hq)).mul_const _)
      ((measurable_cm_out hF hσ hchart i).comp ((measurable_fst.comp measurable_fst).prodMk hq))

end KPlane
