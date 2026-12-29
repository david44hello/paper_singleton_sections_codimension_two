-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.VaryingSource
public import KPlaneVisibility.LowAnnulusFive
public import KPlaneVisibility.Tests
public import KPlaneVisibility.SeqSolve
import all KPlaneVisibility.SourceAE
import all KPlaneVisibility.VaryingSource
import all KPlaneVisibility.Comparison
import all KPlaneVisibility.ExclLowHard

/-!
# The base exponent (Section 9.2)

The projected tests have correlation exponents up to `2s - 5 = 1.984`.

By `varying_source` one exponent above `4 - s = 0.508` is enough, and we prove the exponent one. At the
scale `r = 2^{-i}` the test is compared with the source of `exists_varying`. The differences of the
pairing are bounded on average over the matrices, by `low_annulus_five` for scales below `r` and by
Cauchy--Schwarz with the energy of the test at scale `r` for scales above `r`. This bounds the averaged
energy at scale `r` by a multiple of `r ^ 1.2`, which is summable against `1 / r`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-! ### The lower bound, with one constant for all matrices of the box -/

private lemma be_PA_dist : ∃ L : ℝ, 0 ≤ L ∧ ∀ A ∈ box 3 2 1, ∀ (i : ℕ) (z z' : Z 3 2),
    cell i z = cell i z' → ‖PA A z - PA A z'‖ ≤ L * (2 : ℝ)⁻¹ ^ i := by
  have hc := cc_pos 3 2
  refine ⟨7 * cc 3 2, by positivity, fun A hA i z z' h ↦ ?_⟩
  have h1 : ‖z - z'‖ ≤ cc 3 2 * (2 : ℝ)⁻¹ ^ i :=
    el_near_dist (q := cell i z') (el_self_nbr i h) rfl
  have h2 : PA A z - PA A z' = (z.2 - z'.2) - Matrix.toEuclideanLin A (z.1 - z'.1) := by
    simp only [PA, map_sub]
    abel
  have h3 := el_lin hA (z.1 - z'.1)
  have h4 : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := norm_fst_le (z - z')
  have h5 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := norm_snd_le (z - z')
  rw [h2]
  refine (norm_sub_le _ _).trans ?_
  push_cast at h3
  linarith

private lemma be_comp : ∃ c : ℝ, 0 < c ∧ ∀ A ∈ box 3 2 1, ∀ (μ σ : Measure (Z 3 2))
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] (i : ℕ) (κ : ℝ), 0 ≤ κ →
      (∀ q, κ * σ.real (cube i q) ≤ μ.real (cube i q)) →
      c * κ * (2 : ℝ) ^ (i * 2) * gE ((2 : ℝ)⁻¹ ^ i) (σ.map (PA A)) (σ.map (PA A)) ≤
        J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (σ.map (PA A)) := by
  obtain ⟨L, _, hP⟩ := be_PA_dist
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
  have hr : 0 < √(2 : ℝ) ^ ((2 : ℕ) : ℝ) := Real.rpow_pos_of_pos h2 _
  refine ⟨Real.exp (-L ^ 2) / √(2 : ℝ) ^ ((2 : ℕ) : ℝ), div_pos (Real.exp_pos _) hr, ?_⟩
  intro A hA μ σ _ _ i κ hκ hq
  have ht : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
  unfold J
  rw [pow_aux i 2]
  have hL := hP A hA i
  generalize (2 : ℝ)⁻¹ ^ i = t at ht hL ⊢
  have hs0 : 0 < t / √2 := div_pos ht h2
  have hs : 2 * (t / √2) ^ 2 = t ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hst : t / √2 ≤ t := div_le_self ht.le h1
  have hq2 : t / (t / √2) = √2 := by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ ht.ne']
  have dbl := gE_doubling (σ.map (PA A)) hs0 hst
  rw [hq2] at dbl
  have key := comparison_core A ht hs i hL μ σ hκ hq
  have hX : (0 : ℝ) ≤ (2 : ℝ) ^ (i * 2) := by positivity
  have hc : 0 ≤ Real.exp (-L ^ 2) / √(2 : ℝ) ^ ((2 : ℕ) : ℝ) * κ * (2 : ℝ) ^ (i * 2) :=
    mul_nonneg (mul_nonneg (div_pos (Real.exp_pos _) hr).le hκ) hX
  refine (mul_le_mul_of_nonneg_left dbl hc).trans ?_
  rw [cancel_aux hr]
  exact mul_le_mul_of_nonneg_left key hX

/-! ### The annular estimate for the pieces of a partition -/

private lemma be_radius {K : Set (Z 3 2)} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ K ⊆ Metric.closedBall 0 R := by
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : Z 3 2)
  exact ⟨max R₀ 0, le_max_right _ _,
    hKR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩

private lemma be_carrier {K : Set (Z 3 2)} {s R : ℝ}
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K s σ)
    (hKR : K ⊆ Metric.closedBall 0 R) (A : Mat 3 2) : σ A (Metric.closedBall 0 R)ᶜ = 0 := by
  obtain ⟨F, -, hFs, hF0⟩ := hσ.carrier A
  exact measure_mono_null (compl_subset_compl.2 fun z hz ↦ hKR (hFs hz).1) hF0

/-- The annular estimate at one scale `2^{-l}` for the pieces `S ι` of the source and `T ι` of the
tests, with a constant that depends only on `C`, `L` and the family of tests. -/
private lemma be_ann {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ) (C : ℝ)
    (L : ℕ) : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ W : ℝ, 1 ≤ W → ∀ (μ : Measure (Z 3 2))
      [IsFiniteMeasure μ], μ Kᶜ = 0 → Frost μ (3.492 : ℝ) (C * W) →
      μ univ ≤ ENNReal.ofReal (C * W) → ∀ l : ℕ,
      (∀ x : Z 3 2, ∀ X : ℝ, 1 ≤ X → μ (Metric.closedBall x (X * (2 : ℝ)⁻¹ ^ l)) ≤
        ENNReal.ofReal (C * X ^ (5 : ℝ) * ((2 : ℝ)⁻¹ ^ l) ^ (3.492 : ℝ))) →
      ∀ (N : ℕ) (S T : Fin N → Set (Z 3 2)), (∀ ι, MeasurableSet (T ι)) →
        ∑ ι, μ.restrict (S ι) ≤ (L : ℝ≥0∞) • μ →
        (∀ ν : Measure (Z 3 2), ∑ ι, ν.restrict (T ι) ≤ ν) →
        ∑ ι, ∫⁻ A, ENNReal.ofReal |dop 6 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p)
          ((μ.restrict (S ι)).map (PA A)) (((σ A).restrict (T ι)).map (PA A))) l| ≤
            ENNReal.ofReal (C1 * √W * (2 : ℝ) ^ (-(l : ℝ) * 0.0006)) := by
  obtain ⟨R, hR0, hKR⟩ := be_radius hK
  have hσR := be_carrier hσ hKR
  obtain ⟨Ct, hCt⟩ := el_test (k := 3) (m := 2) (s := 3.492) (d := 3.492) hR0 le_rfl
  have he : max 0 ((3.492 : ℝ) - ((3 : ℕ) : ℝ)) = 0.492 := by norm_num
  rw [he] at hCt
  obtain ⟨C1, hC1⟩ := low_annulus_five (M := 6) le_rfl (C := max (L * C) Ct) (R := R)
  refine ⟨max C1 0, le_max_right _ _, fun W hW μ _ hμK hF hm l hb N S T hT hS hT' ↦ ?_⟩
  have hW0 : 0 ≤ W := by linarith
  have hμR : μ (Metric.closedBall 0 R)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hKR) hμK
  have hle : ∀ {x : ℝ≥0∞} {B : Set (Z 3 2)}, μ B ≤ x →
      (∑ ι, μ.restrict (S ι)) B ≤ (L : ℝ≥0∞) * x := fun {x B} h ↦ by
    refine (Measure.le_iff'.1 hS B).trans ?_
    rw [smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl h
  have hLr : ∀ x : ℝ, (L : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (L * x) := fun x ↦ by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg L), ENNReal.ofReal_natCast]
  have F0 : Frost (∑ ι, μ.restrict (S ι)) (3.492 : ℝ) (max (L * C) Ct * W) := by
    refine el_frost_const (el_frost_smul hF hS) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hW0
  have F1 : (∑ ι, μ.restrict (S ι)) univ ≤ ENNReal.ofReal (max (L * C) Ct * W) := by
    refine (hle hm).trans ?_
    rw [hLr, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hW0)
  have F2 : ∀ x : Z 3 2, ∀ X : ℝ, 1 ≤ X →
      (∑ ι, μ.restrict (S ι)) (Metric.closedBall x (X * (2 : ℝ)⁻¹ ^ l)) ≤
        ENNReal.ofReal (max (L * C) Ct * X ^ (5 : ℝ) * ((2 : ℝ)⁻¹ ^ l) ^ (3.492 : ℝ)) := by
    intro x X hX
    refine (hle (hb x X hX)).trans ?_
    have hX0 : 0 ≤ X := by linarith
    rw [hLr, ← mul_assoc, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  have F3 : ∀ A, ∑ ι, (σ.restrict (hT ι)) A univ ≤ 1 := by
    intro A
    simp only [ProbabilityTheory.Kernel.restrict_apply]
    have h := Measure.le_iff'.1 (hT' (σ A)) univ
    rw [FunLike.coe_sum, Finset.sum_apply] at h
    exact h.trans (hσ.mass_le A)
  have F4 : ∀ ι A, (σ.restrict (hT ι)) A (Metric.closedBall 0 R)ᶜ = 0 := by
    intro ι A
    rw [ProbabilityTheory.Kernel.restrict_apply]
    exact el_null (hσR A)
  have F5 : ∀ ι A, A ∉ box 3 2 1 → (σ.restrict (hT ι)) A = 0 := by
    intro ι A hA
    rw [ProbabilityTheory.Kernel.restrict_apply, hσ.chart A hA, Measure.restrict_zero]
  have F6 : ∀ A, Frost ((∑ ι, (σ.restrict (hT ι)) A).map (PA A)) (0.492 : ℝ)
      (max (L * C) Ct) := by
    intro A
    simp only [ProbabilityTheory.Kernel.restrict_apply]
    refine el_frost_mono ?_ (Measure.map_mono (hT' (σ A)) (el_meas_PA A))
    by_cases hA : A ∈ box 3 2 1
    · exact el_frost_const (hCt A hA (σ A) (hσ.frost A) (hσ.mass_le A) (hσR A)) (le_max_right _ _)
    · rw [hσ.chart A hA]
      intro x t _
      simp
  have h1 := hC1 W hW N (fun ι ↦ μ.restrict (S ι)) (fun ι ↦ σ.restrict (hT ι)) l
    (fun ι ↦ inferInstance) F0 F1 F2 (fun ι ↦ el_null hμR) F3 F4 F5 F6
  simp only [ProbabilityTheory.Kernel.restrict_apply] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (by positivity)

/-! ### The pairing with a fixed source tends to zero -/

private lemma be_meas_dop (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    [ProbabilityTheory.IsFiniteKernel σ] (μ : Measure (Z 3 2)) [IsFiniteMeasure μ] (l : ℕ) :
    Measurable fun A : Mat 3 2 ↦ ENNReal.ofReal |dop 6 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p)
      (μ.map (PA A)) ((σ A).map (PA A))) l| := by
  have h1 := el_dop_meas (fun p (A : Mat 3 2) ↦ J ((2 : ℝ)⁻¹ ^ p) (μ.map (PA A))
    ((σ A).map (PA A))) (fun p ↦ el_measJ σ μ ((2 : ℝ)⁻¹ ^ p)) 6 l
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp h1)

private lemma be_ball_fixed {μ : Measure (Z 3 2)} {C : ℝ} (hC : 0 ≤ C)
    (hμ : Frost μ (3.492 : ℝ) C) {t : ℝ} (ht : 0 < t) (x : Z 3 2) {X : ℝ} (hX : 1 ≤ X) :
    μ (Metric.closedBall x (X * t)) ≤ ENNReal.ofReal (C * X ^ (5 : ℝ) * t ^ (3.492 : ℝ)) := by
  have hX0 : 0 < X := by linarith
  refine (hμ x _ (mul_pos hX0 ht)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.mul_rpow hX0.le ht.le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)

private lemma be_lim {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ)
    {μ : Measure (Z 3 2)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {C₀ : ℝ}
    (hμ₀ : Frost μ (3.492 : ℝ) C₀) :
    ∀ᵐ A : Mat 3 2, Tendsto (fun l : ℕ ↦ J ((2 : ℝ)⁻¹ ^ l) (μ.map (PA A)) ((σ A).map (PA A)))
      atTop (𝓝 0) := by
  obtain ⟨R, hR0, hKR⟩ := be_radius hK
  have hσR := be_carrier hσ hKR
  obtain ⟨C, hC0, hC1, hC2⟩ : ∃ C : ℝ, 0 ≤ C ∧ C₀ ≤ C ∧ μ.real univ ≤ C :=
    ⟨max (max C₀ 0) (μ.real univ), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have hμ : Frost μ (3.492 : ℝ) C := el_frost_const hμ₀ hC1
  have hm : μ univ ≤ ENNReal.ofReal C := by
    rw [← ofReal_measureReal (measure_ne_top μ univ)]
    exact ENNReal.ofReal_le_ofReal hC2
  have : ProbabilityTheory.IsFiniteKernel σ := ⟨⟨1, ENNReal.one_lt_top, hσ.mass_le⟩⟩
  choose N e he hcov using fun r : ℕ ↦ el_cover (k := 3) (m := 2) r R
  obtain ⟨L, hL⟩ := el_nbr_over 3 2
  obtain ⟨C1, -, hC1⟩ := be_ann hK hσ C L
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → Mat 3 2 → ℝ≥0∞, ∀ r i A, G r i A =
      ∑ ι : Fin (N r), ENNReal.ofReal |dop 6 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p)
        ((μ.restrict (nbr r (e r ι))).map (PA A))
        (((σ A).restrict (cube r (e r ι))).map (PA A))) i| := ⟨_, fun _ _ _ ↦ rfl⟩
  have hmeas : ∀ r i (ι : Fin (N r)), Measurable fun A : Mat 3 2 ↦
      ENNReal.ofReal |dop 6 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p)
        ((μ.restrict (nbr r (e r ι))).map (PA A))
        (((σ A).restrict (cube r (e r ι))).map (PA A))) i| := fun r i ι ↦
    be_meas_dop (σ.restrict (el_cube_meas r (e r ι))) (μ.restrict (nbr r (e r ι))) i
  have hGm : ∀ r i, Measurable (G r i) := by
    intro r i
    rw [funext (hG r i)]
    exact Finset.measurable_fun_sum _ fun ι _ ↦ hmeas r i ι
  have hGi : ∀ r i : ℕ, ∫⁻ A, G r i A ≤
      ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(i : ℝ) * (3 * 0.0002))) := by
    intro r i
    have h1 := hC1 1 le_rfl μ hμK (by rwa [mul_one]) (by rwa [mul_one]) i
      (fun x X hX ↦ be_ball_fixed hC0 hμ (el_half_pos i) x hX) (N r)
      (fun ι ↦ nbr r (e r ι)) (fun ι ↦ cube r (e r ι)) (fun ι ↦ el_cube_meas r (e r ι))
      (hL μ r (N r) (e r) (he r)) (fun ν ↦ el_cube_over ν r (he r))
    simp only [hG]
    rw [lintegral_finsetSum _ fun ι _ ↦ hmeas r i ι]
    refine h1.trans (le_of_eq ?_)
    rw [Real.sqrt_one, mul_one]
    norm_num
  filter_upwards [el_ae G hGm (by norm_num) hGi] with A hA
  obtain ⟨S, hS0, hS⟩ := hA
  obtain ⟨F, hF, hFs, hF0⟩ := hσ.carrier A
  have : IsFiniteMeasure (σ A) := ⟨(hσ.mass_le A).trans_lt ENNReal.one_lt_top⟩
  obtain ⟨Cn, hCn⟩ : ∃ Cn : ℝ, Cn = (2 : ℝ) ^ (((6 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) *
      (C * cc 3 2 ^ (3.492 : ℝ)) := ⟨_, rfl⟩
  have hβ : ∀ n : ℕ, (0.00025 : ℝ) ≠ n := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero] at hn
      norm_num at hn
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      rw [← hn] at h1
      norm_num at h1
  obtain ⟨C', hC'⟩ := seq_bound 6 0.00025 (max S Cn) hβ (by norm_num)
    (fun i ↦ J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) ((σ A).map (PA A))) fun r ↦
    ⟨fun i ↦ ∑ ι, J ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (nbr r (e r ι))).map (PA A))
        (((σ A).restrict (cube r (e r ι))).map (PA A)),
      fun i ↦ ∑ ι, J ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (nbr r (e r ι))ᶜ).map (PA A))
        (((σ A).restrict (cube r (e r ι))).map (PA A)),
      fun i ↦ el_split _ A (hσR A) r (he r) (hcov r), by
        obtain ⟨η, hη, hsep⟩ := el_eta A hK hF hFs (el_half_pos r)
        exact el_tend 2 hη _ fun i ↦ el_far hμK hF0 A r hη hsep (e r) (el_half_pos i), by
        intro i hi
        have h1 := hS r i hi
        rw [hG, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
          ENNReal.ofReal_le_ofReal_iff (mul_nonneg hS0 (Real.rpow_nonneg t2.le _))] at h1
        refine le_trans (el_dop_abs (fun ι p ↦ J ((2 : ℝ)⁻¹ ^ p)
          ((μ.restrict (nbr r (e r ι))).map (PA A))
          (((σ A).restrict (cube r (e r ι))).map (PA A))) 6 i) (h1.trans ?_)
        have h2 : (4 : ℝ) ^ (-(i : ℝ) * 0.00025) =
            (2 : ℝ) ^ (-(i : ℝ) * (5 / 2 * 0.0002)) := by
          rw [el_four]
          congr 1
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg t2.le _), by
        intro i _ hi
        have h1 := el_near hC0 hμ (hσ.mass_le A) A r (he r) (el_half_pos i)
        have h2 := el_near_num (m := 2) (β := 0.00025) (d := 3.492) hC0 (cc_pos 3 2)
          (by norm_num) hi
        rw [← hCn] at h2
        exact (h1.trans h2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _))⟩
  have hq : Tendsto (fun i : ℕ ↦ C' * ((4 : ℝ) ^ (-(0.00025 : ℝ))) ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 4)
        (by norm_num : -(0.00025 : ℝ) < 0))).const_mul C'
  refine squeeze_zero_norm (fun i ↦ ?_) hq
  rw [Real.norm_eq_abs, ← Real.rpow_mul_natCast (by norm_num)]
  refine (hC' i).trans (le_of_eq ?_)
  congr 2
  ring

/-! ### Scales below the scale of the source -/

private noncomputable def WW (i : ℕ) : ℝ := (2 : ℝ) ^ ((i : ℝ) * (5 - 3.492))

private lemma WW_pos (i : ℕ) : 0 < WW i := Real.rpow_pos_of_pos (by norm_num) _

private lemma WW_one (i : ℕ) : 1 ≤ WW i :=
  Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg i) (by norm_num))

private lemma be_five (x : ℝ) : x ^ (5 : ℝ) = x ^ 5 := by
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma be_src_frost {C : ℝ} (hC : 0 < C) {i : ℕ} {ρ : Measure (Z 3 2)}
    (hρ : Src 3.492 C i ρ) : Frost ρ (3.492 : ℝ) (C * WW i) := by
  intro x t ht
  have hW := WW_one i
  have hW0 := WW_pos i
  rcases le_total t ((2 : ℝ)⁻¹ ^ i) with h | h
  · refine (hρ.2.1 x t ht h).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hW) (by positivity)
  · rcases le_total t 1 with h1 | h1
    · refine (hρ.2.2 x t h).trans (ENNReal.ofReal_le_ofReal ?_)
      change C * WW i * t ^ (5 : ℝ) ≤ _
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht h1 (by norm_num)) (by positivity)
    · refine ((measure_mono (subset_univ _)).trans hρ.1).trans (ENNReal.ofReal_le_ofReal ?_)
      change C * WW i ≤ _
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 (by norm_num))

private lemma be_src_ball {C : ℝ} (hC : 0 < C) {i : ℕ} {ρ : Measure (Z 3 2)}
    (hρ : Src 3.492 C i ρ) {l : ℕ} (hl : i ≤ l) (x : Z 3 2) {X : ℝ} (hX : 1 ≤ X) :
    ρ (Metric.closedBall x (X * (2 : ℝ)⁻¹ ^ l)) ≤
      ENNReal.ofReal (C * X ^ (5 : ℝ) * ((2 : ℝ)⁻¹ ^ l) ^ (3.492 : ℝ)) := by
  have ht := el_half_pos l
  have htr : (2 : ℝ)⁻¹ ^ l ≤ (2 : ℝ)⁻¹ ^ i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  have hW : (2 : ℝ) ^ ((i : ℝ) * (5 - 3.492)) * ((2 : ℝ)⁻¹ ^ i) ^ (5 - 3.492 : ℝ) ≤ 1 := by
    rw [vs_rpow, ← Real.rpow_add (by norm_num)]
    refine le_of_eq ?_
    rw [show (i : ℝ) * (5 - 3.492) + -(i : ℝ) * (5 - 3.492) = 0 by ring, Real.rpow_zero]
  have hX0 : 0 < X := by linarith
  obtain ⟨a1, a2⟩ := vs_scale (s := 3.492) (by norm_num) (by norm_num) ht htr hX
    (Real.rpow_nonneg (by norm_num) _) hW
  rw [be_five]
  rcases le_total (X * (2 : ℝ)⁻¹ ^ l) ((2 : ℝ)⁻¹ ^ i) with h | h
  · refine (hρ.2.1 x _ (by positivity) h).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left a1 hC.le
  · refine (hρ.2.2 x _ h).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left a2 hC.le

private lemma be_fine {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ) {C : ℝ}
    (hC : 0 < C) : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (i : ℕ) (ρ : Measure (Z 3 2)) [IsFiniteMeasure ρ],
      ρ Kᶜ = 0 → Src 3.492 C i ρ → ∀ l : ℕ, i ≤ l →
        ∫⁻ A, ENNReal.ofReal |dop 6 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) (ρ.map (PA A))
          ((σ A).map (PA A))) l| ≤
            ENNReal.ofReal (C1 * √(WW i) * (2 : ℝ) ^ (-(l : ℝ) * 0.0006)) := by
  obtain ⟨C1, h0, h⟩ := be_ann hK hσ C 1
  refine ⟨C1, h0, fun i ρ _ hρK hρ l hl ↦ ?_⟩
  have h1 := h (WW i) (WW_one i) ρ hρK (be_src_frost hC hρ) hρ.1 l
    (fun x X hX ↦ be_src_ball hC hρ hl x hX) 1 (fun _ ↦ univ) (fun _ ↦ univ)
    (fun _ ↦ MeasurableSet.univ) (by simp) (by simp)
  simpa using h1

/-! ### Scales above the scale of the source -/

private lemma be_gE_II {t : ℝ} (ht : 0 < t) (A : Mat 3 2) (α β : Measure (Z 3 2))
    [IsFiniteMeasure α] [IsFiniteMeasure β] :
    gE t (α.map (PA A)) (β.map (PA A)) = II t A α β :=
  mul_left_cancel₀ (Real.rpow_pos_of_pos ht _).ne' (el_J t A α β)

private lemma be_meas_E (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    [ProbabilityTheory.IsFiniteKernel σ] {t : ℝ} (ht : 0 < t) :
    Measurable fun A : Mat 3 2 ↦ gE t ((σ A).map (PA A)) ((σ A).map (PA A)) := by
  have : SecondCountableTopology (Mat 3 2) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 3 → ℝ))
  have h : StronglyMeasurable fun x : Mat 3 2 × Z 3 2 ↦ ∫ w, kr t x.1 x.2 w ∂(σ x.1) :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := σ.comap Prod.fst measurable_fst)
      (f := fun y : (Mat 3 2 × Z 3 2) × Z 3 2 ↦ kr t y.1.1 y.1.2 y.2)
      (el_cont_kr t).stronglyMeasurable
  have h2 : StronglyMeasurable fun A : Mat 3 2 ↦ ∫ z, ∫ w, kr t A z w ∂(σ A) ∂(σ A) :=
    StronglyMeasurable.integral_kernel_prod_right' (κ := σ)
      (f := fun x : Mat 3 2 × Z 3 2 ↦ ∫ w, kr t x.1 x.2 w ∂(σ x.1)) h
  rw [show (fun A : Mat 3 2 ↦ gE t ((σ A).map (PA A)) ((σ A).map (PA A))) =
    fun A ↦ ∫ z, ∫ w, kr t A z w ∂(σ A) ∂(σ A) from funext fun A ↦ be_gE_II ht A (σ A) (σ A)]
  exact h2.measurable

private lemma be_E_le {t : ℝ} (ht : 0 < t) (A : Mat 3 2) (α β : Measure (Z 3 2))
    [IsFiniteMeasure α] [IsFiniteMeasure β] {a : ℝ} (hα : α.real univ ≤ a) (hβ : β univ ≤ 1) :
    |gE t (α.map (PA A)) (β.map (PA A))| ≤ a := by
  rw [be_gE_II ht]
  have h1 := el_II_le t A α β (ε := 1)
    (ae_of_all _ fun z ↦ ae_of_all _ fun w ↦ kr_le_one t A z w)
  have h2 : β.real univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hβ)
  rw [one_mul] at h1
  have h3 := mul_le_mul h2 hα measureReal_nonneg zero_le_one
  linarith

/-- The averaged energy of the projected tests at scale `2^{-i}`. -/
private noncomputable def VV (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ A in box 3 2 1, ENNReal.ofReal (gE ((2 : ℝ)⁻¹ ^ i) ((σ A).map (PA A)) ((σ A).map (PA A)))

private lemma VV_lt {K : Set (Z 3 2)} {s : ℝ} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    (hσ : TestFamily K s σ) (i : ℕ) : VV σ i < ∞ := by
  refine (lintegral_mono (g := fun _ ↦ 1) fun A ↦ ?_).trans_lt ?_
  · haveI : IsFiniteMeasure (σ A) := ⟨(hσ.mass_le A).trans_lt ENNReal.one_lt_top⟩
    have h2 : (σ A).real univ ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hσ.mass_le A)
    exact ENNReal.ofReal_le_one.2 ((le_abs_self _).trans
      (be_E_le (el_half_pos i) A (σ A) (σ A) h2 (hσ.mass_le A)))
  · rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
    exact el_box 3 2

private lemma be_gZ {C c : ℝ} (hC : 0 < C) (hc : 0 < c) {i l : ℕ} (hl : l ≤ i)
    {ρ : Measure (Z 3 2)} [IsFiniteMeasure ρ] (hρ : Src 3.492 C i ρ) :
    gZ c ((2 : ℝ)⁻¹ ^ l) ρ ≤ (C * C * ∑' L : ℕ, Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5) *
      (WW i ^ 2 * ((2 : ℝ)⁻¹ ^ l) ^ 5) := by
  have hS : 0 ≤ ∑' L : ℕ, Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5 :=
    tsum_nonneg fun L => by positivity
  have hW0 := WW_pos i
  have ht := el_half_pos l
  have hrt : (2 : ℝ)⁻¹ ^ i ≤ (2 : ℝ)⁻¹ ^ l :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  have h1 : ρ.real univ ≤ C * WW i := ENNReal.toReal_le_of_le_ofReal (by positivity) hρ.1
  refine (vs_gZ hc ht (D := C * WW i * ((2 : ℝ)⁻¹ ^ l) ^ 5) (by positivity) fun z L ↦ ?_).trans ?_
  · have hL : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    refine (hρ.2.2 z _ (hrt.trans (le_mul_of_one_le_left ht.le hL))).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    change C * WW i * (((L : ℝ) + 1) * (2 : ℝ)⁻¹ ^ l) ^ (5 : ℝ) = _
    rw [be_five]
    ring
  · refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity) hS)).trans (le_of_eq ?_)
    ring

private lemma be_scale {i l : ℕ} (hl : l ≤ i) (ν : Measure (E 2)) [IsFiniteMeasure ν] :
    ((2 : ℝ)⁻¹ ^ l) ^ (-((2 : ℕ) : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) ν ν ≤
      ((2 : ℝ) ^ i) ^ 2 * gE ((2 : ℝ)⁻¹ ^ i) ν ν := by
  have hr := el_half_pos i
  have ht := el_half_pos l
  have hrt : (2 : ℝ)⁻¹ ^ i ≤ (2 : ℝ)⁻¹ ^ l :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  refine (mul_le_mul_of_nonneg_left (gE_doubling ν hr hrt) (by positivity)).trans (le_of_eq ?_)
  rw [Real.rpow_neg ht.le, Real.rpow_natCast, Real.rpow_natCast, ← mul_assoc]
  congr 1
  have h2 : (2 : ℝ) ^ i = ((2 : ℝ)⁻¹ ^ i)⁻¹ := by rw [inv_pow, inv_inv]
  rw [h2]
  field_simp

private lemma be_half (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (√x) = ENNReal.ofReal x ^ (1 / 2 : ℝ) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]

private lemma be_SE_nonneg (M : ℕ) (t : ℝ) (α : Measure (E 2)) : 0 ≤ SE M t α := by
  unfold SE
  refine integral_nonneg fun ξ => ?_
  change (0 : ℝ) ≤ ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
    Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)
  positivity

/-- Cauchy--Schwarz in the matrix. -/
private lemma be_cs {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    [ProbabilityTheory.IsFiniteKernel σ] {ρ : Measure (Z 3 2)} [IsFiniteMeasure ρ] {i l : ℕ}
    {X : ℝ} (hX : 0 ≤ X) (hV : VV σ i < ∞)
    (h : ∫⁻ A in box 3 2 1, ENNReal.ofReal (SE 6 ((2 : ℝ)⁻¹ ^ l) (ρ.map (PA A))) ≤
      ENNReal.ofReal X) :
    ∫⁻ A in box 3 2 1, ENNReal.ofReal (√(SE 6 ((2 : ℝ)⁻¹ ^ l) (ρ.map (PA A))) *
      √(gE ((2 : ℝ)⁻¹ ^ i) ((σ A).map (PA A)) ((σ A).map (PA A)))) ≤
        ENNReal.ofReal (√X * √(VV σ i).toReal) := by
  have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict (box 3 2 1))
    (measurable_ofReal_SE 6 ((2 : ℝ)⁻¹ ^ l) ρ).aemeasurable
    (be_meas_E σ (el_half_pos i)).ennreal_ofReal.aemeasurable
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ∀ A : Mat 3 2, ENNReal.ofReal (√(SE 6 ((2 : ℝ)⁻¹ ^ l) (ρ.map (PA A))) *
      √(gE ((2 : ℝ)⁻¹ ^ i) ((σ A).map (PA A)) ((σ A).map (PA A)))) =
      ENNReal.ofReal (SE 6 ((2 : ℝ)⁻¹ ^ l) (ρ.map (PA A))) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (gE ((2 : ℝ)⁻¹ ^ i) ((σ A).map (PA A)) ((σ A).map (PA A))) ^
          (1 / 2 : ℝ) := fun A ↦ by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), be_half _ (be_SE_nonneg _ _ _),
      be_half _ (vs_gE_nonneg _ _ _)]
  rw [lintegral_congr h2]
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), be_half _ hX, be_half _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hV.ne]
  exact mul_le_mul' (ENNReal.rpow_le_rpow h (by norm_num)) le_rfl

private lemma be_coarse {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}
    (hσ : TestFamily K 3.492 σ) {C : ℝ} (hC : 0 < C) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ (i : ℕ) (ρ : Measure (Z 3 2)) [IsFiniteMeasure ρ],
      Src 3.492 C i ρ → ∀ l : ℕ, l ≤ i →
        ∫⁻ A in box 3 2 1, ENNReal.ofReal |dop 6 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) (ρ.map (PA A))
          ((σ A).map (PA A))) l| ≤ ENNReal.ofReal (C2 * (WW i * (2 : ℝ) ^ i *
            (2 : ℝ) ^ (-(l : ℝ) * (3 / 2)) * √(VV σ i).toReal)) := by
  have : ProbabilityTheory.IsFiniteKernel σ := ⟨⟨1, ENNReal.one_lt_top, hσ.mass_le⟩⟩
  obtain ⟨CD, hCD0, hCD⟩ := dop_J_le 2 6
  obtain ⟨C3, c, hC3, hc, H⟩ := lintegral_SE_le (k := 3) (m := 2) (by norm_num) (by norm_num) 6
    (by norm_num) 1 one_pos
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = ∑' L : ℕ, Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5 := ⟨_, rfl⟩
  have hS : 0 ≤ S := by
    rw [hSd]
    exact tsum_nonneg fun L => by positivity
  refine ⟨CD * √(C3 * (C * C * S)), by positivity, fun i ρ _ hρ l hl ↦ ?_⟩
  have ht := el_half_pos l
  have hW0 := WW_pos i
  have hZ := be_gZ hC hc hl hρ
  rw [← hSd] at hZ
  have hSE : ∫⁻ A in box 3 2 1, ENNReal.ofReal (SE 6 ((2 : ℝ)⁻¹ ^ l) (ρ.map (PA A))) ≤
      ENNReal.ofReal (C3 * (C * C * S) * (WW i * (2 : ℝ) ^ (-(l : ℝ) * (3 / 2))) ^ 2) := by
    refine (H ρ _ ht).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left hZ (by positivity)).trans (le_of_eq ?_)
    have e1 : ((2 : ℝ)⁻¹ ^ l) ^ (-((2 : ℕ) : ℝ)) * ((2 : ℝ)⁻¹ ^ l) ^ 5 =
        ((2 : ℝ) ^ (-(l : ℝ) * (3 / 2))) ^ 2 := by
      rw [← be_five, el_two_pow, el_two_pow, ← Real.rpow_add t2, sq, ← Real.rpow_add t2]
      congr 1
      push_cast
      ring
    rw [mul_pow, ← e1]
    ring
  have hcs := be_cs (σ := σ) (ρ := ρ) (i := i) (l := l) (by positivity) (VV_lt hσ i) hSE
  have hpt : ∀ A : Mat 3 2, ENNReal.ofReal |dop 6 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) (ρ.map (PA A))
      ((σ A).map (PA A))) l| ≤ ENNReal.ofReal (CD * (2 : ℝ) ^ i) *
        ENNReal.ofReal (√(SE 6 ((2 : ℝ)⁻¹ ^ l) (ρ.map (PA A))) *
          √(gE ((2 : ℝ)⁻¹ ^ i) ((σ A).map (PA A)) ((σ A).map (PA A)))) := by
    intro A
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hCD _ _ l).trans ?_)
    have h1 := Real.sqrt_le_sqrt (be_scale hl ((σ A).map (PA A)))
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h1
    refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hCD0 (Real.sqrt_nonneg _))).trans
      (le_of_eq ?_)
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl hcs).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity) ((WW i * (2 : ℝ) ^ (-(l : ℝ) * (3 / 2))) ^ 2),
    Real.sqrt_sq (by positivity)]
  ring

/-! ### The averaged recursion -/

/-- The solution of the difference equation, integrated over a parameter. -/
private lemma be_avg : ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (α : Type) [MeasurableSpace α] (ν : Measure α)
    (a : α → ℕ → ℝ), (∀ l, Measurable fun x ↦ ENNReal.ofReal |dop 6 (a x) l|) →
    (∀ᵐ x ∂ν, Tendsto (a x) atTop (𝓝 0)) → ∀ B : ℝ, (∀ x, ∀ n < 6, |a x n| ≤ B) →
    ∀ i : ℕ, ∑' n, ∫⁻ x, ENNReal.ofReal |dop 6 (a x) (i + n)| ∂ν ≠ ∞ →
      ∫⁻ x, ENNReal.ofReal |a x i| ∂ν ≤ ENNReal.ofReal Cs *
        (∑' n, ∫⁻ x, ENNReal.ofReal |dop 6 (a x) (i + n)| ∂ν +
          ∑ n ∈ Finset.range i, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (i - n)) *
            ∫⁻ x, ENNReal.ofReal |dop 6 (a x) n| ∂ν +
          ENNReal.ofReal ((4 : ℝ)⁻¹ ^ i * (6 * B)) * ν univ) := by
  obtain ⟨Cs, hCs, hsol⟩ := seq_solve 6 (by norm_num)
  refine ⟨Cs, hCs, fun α _ ν a hm hlim B hB i hfin ↦ ?_⟩
  have hts : Measurable fun x ↦ ∑' n, ENNReal.ofReal |dop 6 (a x) (i + n)| :=
    Measurable.tsum fun n ↦ hm (i + n)
  have hsum : Measurable fun x ↦ ∑ n ∈ Finset.range i, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (i - n)) *
      ENNReal.ofReal |dop 6 (a x) n| :=
    Finset.measurable_fun_sum _ fun n _ ↦ (hm n).const_mul _
  have hint : ∫⁻ x, ∑' n, ENNReal.ofReal |dop 6 (a x) (i + n)| ∂ν =
      ∑' n, ∫⁻ x, ENNReal.ofReal |dop 6 (a x) (i + n)| ∂ν :=
    lintegral_tsum fun n ↦ (hm (i + n)).aemeasurable
  have hae : ∀ᵐ x ∂ν, ENNReal.ofReal |a x i| ≤ ENNReal.ofReal Cs *
      (∑' n, ENNReal.ofReal |dop 6 (a x) (i + n)| +
        ∑ n ∈ Finset.range i, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (i - n)) *
          ENNReal.ofReal |dop 6 (a x) n| + ENNReal.ofReal ((4 : ℝ)⁻¹ ^ i * (6 * B))) := by
    filter_upwards [hlim, ae_lt_top hts (by rwa [hint])] with x hx hx2
    have hs1 : Summable fun n ↦ |dop 6 (a x) (i + n)| := by
      have h1 := ENNReal.summable_toReal hx2.ne
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h1
    have hs2 : Summable fun n ↦ |dop 6 (a x) n| := by
      rw [← summable_nat_add_iff i]
      simpa only [add_comm i] using hs1
    have h2 := hsol (a x) hx hs2 i
    have h3 : ∑ n ∈ Finset.range 6, |a x n| ≤ 6 * B := by
      refine (Finset.sum_le_card_nsmul _ _ B fun n hn ↦ hB x n (Finset.mem_range.1 hn)).trans
        (le_of_eq ?_)
      simp
    have hr0 : ∀ n ∈ Finset.range i, 0 ≤ (4 : ℝ)⁻¹ ^ (i - n) * |dop 6 (a x) n| := fun n _ ↦
      mul_nonneg (by positivity) (abs_nonneg _)
    have hB0 : 0 ≤ 6 * B := (Finset.sum_nonneg fun n _ ↦ abs_nonneg _).trans h3
    have ht0 : 0 ≤ ∑' n, |dop 6 (a x) (i + n)| := tsum_nonneg fun n ↦ abs_nonneg _
    have h4 : |a x i| ≤ Cs * (∑' n, |dop 6 (a x) (i + n)| +
        ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |dop 6 (a x) n| +
          (4 : ℝ)⁻¹ ^ i * (6 * B)) :=
      h2.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by positivity))) hCs)
    refine (ENNReal.ofReal_le_ofReal h4).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hCs,
      ENNReal.ofReal_add (add_nonneg ht0 (Finset.sum_nonneg hr0)) (by positivity),
      ENNReal.ofReal_add ht0 (Finset.sum_nonneg hr0),
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ abs_nonneg _) hs1,
      ENNReal.ofReal_sum_of_nonneg hr0]
    simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ (i - _) by positivity)]
  refine (lintegral_mono_ae hae).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
    lintegral_add_left hts, hint, lintegral_const, lintegral_finsetSum _ fun n _ ↦
      (hm n).const_mul _]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma be_geom {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (i : ℕ) :
    ∑ n ∈ Finset.range i, x ^ (i - n) ≤ x / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  induction i with
  | zero => simpa using div_nonneg hx0.le h1x.le
  | succ i ih =>
    have h1 : ∑ n ∈ Finset.range (i + 1), x ^ (i + 1 - n) =
        x * (∑ n ∈ Finset.range i, x ^ (i - n) + 1) := by
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have h2 : i + 1 - n = (i - n) + 1 := by
          have := Finset.mem_range.1 hn
          omega
        rw [h2, pow_succ, mul_comm]
      · simp
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (add_le_add ih le_rfl) hx0.le).trans (le_of_eq ?_)
    field_simp
    ring

/-- The weights of the coarse scales. -/
private lemma be_weight {i n : ℕ} (hn : n ≤ i) :
    (4 : ℝ)⁻¹ ^ (i - n) * ((2 : ℝ) ^ i * (2 : ℝ) ^ (-(n : ℝ) * (3 / 2))) =
      (2 : ℝ) ^ (-(i : ℝ) / 2) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (i - n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : n + d - n = d := by omega
  have e4 : (4 : ℝ)⁻¹ ^ d = (2 : ℝ) ^ (-(d : ℝ) * 2) := by
    rw [← el_two_pow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul,
      mul_comm, pow_mul]
    norm_num
  rw [e, e4, ← Real.rpow_natCast 2 (n + d), ← Real.rpow_mul_natCast t2.le,
    ← Real.rpow_add t2, ← Real.rpow_add t2, ← Real.rpow_add t2]
  congr 1
  push_cast
  ring

/-- The pairing at the first scales. -/
private lemma be_start {C : ℝ} (hC : 0 < C) {i : ℕ} {ρ : Measure (Z 3 2)} [IsFiniteMeasure ρ]
    (hρ : Src 3.492 C i ρ) (A : Mat 3 2) {ν : Measure (Z 3 2)} [IsFiniteMeasure ν]
    (hν : ν univ ≤ 1) {n : ℕ} (hn : n < 6) :
    |J ((2 : ℝ)⁻¹ ^ n) (ρ.map (PA A)) (ν.map (PA A))| ≤ 4096 * (C * WW i) := by
  have hW0 := WW_pos i
  have h1 : ρ.real univ ≤ C * WW i := ENNReal.toReal_le_of_le_ofReal (by positivity) hρ.1
  have h2 := be_E_le (el_half_pos n) A ρ ν h1 hν
  have h3 : ((2 : ℝ)⁻¹ ^ n) ^ (-((2 : ℕ) : ℝ)) ≤ 4096 := by
    rw [pow_aux n 2]
    calc (2 : ℝ) ^ (n * 2) ≤ (2 : ℝ) ^ 12 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 4096 := by norm_num
  have h4 : 0 ≤ ((2 : ℝ)⁻¹ ^ n) ^ (-((2 : ℕ) : ℝ)) := by positivity
  unfold J
  rw [abs_mul, abs_of_nonneg h4]
  exact mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)

private lemma be_solve {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ) {C : ℝ}
    (hC : 0 < C) : ∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ (i : ℕ) (ρ : Measure (Z 3 2)) [IsFiniteMeasure ρ],
      ρ Kᶜ = 0 → Src 3.492 C i ρ →
        ∫⁻ A in box 3 2 1, ENNReal.ofReal |J ((2 : ℝ)⁻¹ ^ i) (ρ.map (PA A)) ((σ A).map (PA A))| ≤
          ENNReal.ofReal (C3 * (√(WW i) +
            WW i * (2 : ℝ) ^ (-(i : ℝ) / 2) * √(VV σ i).toReal + WW i * (4 : ℝ)⁻¹ ^ i)) := by
  have : ProbabilityTheory.IsFiniteKernel σ := ⟨⟨1, ENNReal.one_lt_top, hσ.mass_le⟩⟩
  obtain ⟨C1, hC1, hfine⟩ := be_fine hK hσ hC
  obtain ⟨C2, hC2, hcoarse⟩ := be_coarse hσ hC
  obtain ⟨Cs, hCs, havg⟩ := be_avg
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2 : ℝ) ^ (-(0.0006 : ℝ)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.rpow_pos_of_pos t2 _
  have hq1 : q < 1 := by
    rw [hq]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hy0 : 0 < y := by
    rw [hy]
    exact Real.rpow_pos_of_pos t2 _
  have hy1 : y < 1 := by
    rw [hy]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1 - q)⁻¹ := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact inv_nonneg.2 (by linarith)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = y / (1 - y) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact div_nonneg hy0.le (by linarith)
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (volume (box 3 2 1)).toReal := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact ENNReal.toReal_nonneg
  refine ⟨Cs * (C1 * Q + C2 * Y + 6 * (4096 * C) * v), by positivity, fun i ρ _ hρK hρ ↦ ?_⟩
  have hW0 := WW_pos i
  have hFr := be_src_frost hC hρ
  have hlim : ∀ᵐ A ∂(volume.restrict (box 3 2 1)), Tendsto (fun l : ℕ ↦
      J ((2 : ℝ)⁻¹ ^ l) (ρ.map (PA A)) ((σ A).map (PA A))) atTop (𝓝 0) :=
    ae_restrict_of_ae (be_lim hK hσ hρK hFr)
  have hT1 : ∑' n, ∫⁻ A in box 3 2 1, ENNReal.ofReal |dop 6 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p)
      (ρ.map (PA A)) ((σ A).map (PA A))) (i + n)| ≤ ENNReal.ofReal (C1 * √(WW i) * Q) := by
    have hg := (summable_geometric_of_lt_one hq0.le hq1).mul_left (C1 * √(WW i))
    rw [hQ, ← tsum_geometric_of_lt_one hq0.le hq1, ← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hg]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    refine (setLIntegral_le_lintegral _ _).trans ((hfine i ρ hρK hρ (i + n)
      (Nat.le_add_right i n)).trans (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hq, ← Real.rpow_mul_natCast t2.le]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := Nat.cast_nonneg (α := ℝ) i
    push_cast
    linarith
  have hT2 : ∑ n ∈ Finset.range i, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (i - n)) *
      ∫⁻ A in box 3 2 1, ENNReal.ofReal |dop 6 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p)
        (ρ.map (PA A)) ((σ A).map (PA A))) n| ≤
      ENNReal.ofReal (C2 * (WW i * (2 : ℝ) ^ (-(i : ℝ) / 2) * √(VV σ i).toReal) * Y) := by
    have h1 : ∀ n ∈ Finset.range i, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (i - n)) *
        ∫⁻ A in box 3 2 1, ENNReal.ofReal |dop 6 (fun p ↦ J ((2 : ℝ)⁻¹ ^ p)
          (ρ.map (PA A)) ((σ A).map (PA A))) n| ≤
        ENNReal.ofReal (C2 * (WW i * (2 : ℝ) ^ (-(i : ℝ) / 2) * √(VV σ i).toReal) *
          y ^ (i - n)) := by
      intro n hn
      have hni := (Finset.mem_range.1 hn).le
      refine (mul_le_mul' le_rfl (hcoarse i ρ hρ n hni)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hw := be_weight hni
      rw [← hy] at hw
      calc _ = C2 * (WW i * ((4 : ℝ)⁻¹ ^ (i - n) * ((2 : ℝ) ^ i *
            (2 : ℝ) ^ (-(n : ℝ) * (3 / 2)))) * √(VV σ i).toReal) := by ring
        _ = _ := by
            rw [hw]
            ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity, ← Finset.mul_sum, hY]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (be_geom hy0 hy1 i) (by positivity))
  have hT3 : ENNReal.ofReal ((4 : ℝ)⁻¹ ^ i * (6 * (4096 * (C * WW i)))) *
      (volume.restrict (box 3 2 1) : Measure (Mat 3 2)) univ =
      ENNReal.ofReal (6 * (4096 * C) * v * (WW i * (4 : ℝ)⁻¹ ^ i)) := by
    rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal (el_box 3 2).ne, ← hv,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have h := havg (Mat 3 2) (volume.restrict (box 3 2 1))
    (fun A l ↦ J ((2 : ℝ)⁻¹ ^ l) (ρ.map (PA A)) ((σ A).map (PA A)))
    (fun l ↦ be_meas_dop σ ρ l) hlim (4096 * (C * WW i))
    (fun A n hn ↦ be_start hC hρ A (hσ.mass_le A) hn) i
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT1)
  refine h.trans ((mul_le_mul' le_rfl (add_le_add (add_le_add hT1 hT2) hT3.le)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hCs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc Cs]
  refine mul_le_mul_of_nonneg_left ?_ hCs
  have a1 : 0 ≤ √(WW i) := Real.sqrt_nonneg _
  have a2 : 0 ≤ WW i * (2 : ℝ) ^ (-(i : ℝ) / 2) * √(VV σ i).toReal := by positivity
  have a3 : 0 ≤ WW i * (4 : ℝ)⁻¹ ^ i := by positivity
  generalize √(WW i) = x1 at a1 ⊢
  generalize WW i * (2 : ℝ) ^ (-(i : ℝ) / 2) * √(VV σ i).toReal = x2 at a2 ⊢
  generalize WW i * (4 : ℝ)⁻¹ ^ i = x3 at a3 ⊢
  have b1 : 0 ≤ C1 * Q := by positivity
  have b2 : 0 ≤ C2 * Y := by positivity
  have b3 : 0 ≤ 6 * (4096 * C) * v := by positivity
  nlinarith [mul_nonneg b1 a2, mul_nonneg b1 a3, mul_nonneg b2 a1, mul_nonneg b2 a3,
    mul_nonneg b3 a1, mul_nonneg b3 a2]

/-! ### The bound of the averaged energies -/

private lemma be_quad {D y u : ℝ} (h : u ^ 2 ≤ D * (2 * y ^ 2 + y * u)) :
    u ^ 2 ≤ (4 * D + D ^ 2) * y ^ 2 := by
  nlinarith [sq_nonneg (u - D * y)]

private lemma be_num {c C3 : ℝ} (hc : 0 < c) (hC3 : 0 ≤ C3) (i : ℕ) {U : ℝ} (hU : 0 ≤ U)
    (h : c * (2 : ℝ) ^ (i * 2) * U ≤ C3 * (√(WW i) + WW i * (2 : ℝ) ^ (-(i : ℝ) / 2) * √U +
      WW i * (4 : ℝ)⁻¹ ^ i)) :
    U ≤ (4 * (C3 / c) + (C3 / c) ^ 2) * (2 : ℝ) ^ (-(i : ℝ) * 1.2) := by
  have hi := Nat.cast_nonneg (α := ℝ) i
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (2 : ℝ) ^ (-(i : ℝ) * 0.6) := ⟨_, rfl⟩
  have hy0 : 0 < y := by
    rw [hy]
    exact Real.rpow_pos_of_pos t2 _
  have hy2 : (2 : ℝ) ^ (-(i : ℝ) * 1.2) = y ^ 2 := by
    rw [hy, sq, ← Real.rpow_add t2]
    congr 1
    ring
  have hT : (2 : ℝ) ^ (i * 2) = (2 : ℝ) ^ ((i : ℝ) * 2) := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have hT0 : 0 < (2 : ℝ) ^ ((i : ℝ) * 2) := Real.rpow_pos_of_pos t2 _
  have e1 : √(WW i) ≤ (2 : ℝ) ^ ((i : ℝ) * 2) * y ^ 2 := by
    rw [Real.sqrt_eq_rpow, WW, ← Real.rpow_mul t2.le, ← hy2, ← Real.rpow_add t2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e2 : WW i * (2 : ℝ) ^ (-(i : ℝ) / 2) ≤ (2 : ℝ) ^ ((i : ℝ) * 2) * y := by
    rw [WW, hy, ← Real.rpow_add t2, ← Real.rpow_add t2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e3 : WW i * (4 : ℝ)⁻¹ ^ i ≤ (2 : ℝ) ^ ((i : ℝ) * 2) * y ^ 2 := by
    have e4 : (4 : ℝ)⁻¹ ^ i = (2 : ℝ) ^ (-(i : ℝ) * 2) := by
      rw [← el_two_pow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul,
        mul_comm, pow_mul]
      norm_num
    rw [e4, WW, ← hy2, ← Real.rpow_add t2, ← Real.rpow_add t2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hs := Real.sqrt_nonneg U
  have hsq := Real.sq_sqrt hU
  rw [hT] at h
  rw [hy2]
  generalize (2 : ℝ) ^ ((i : ℝ) * 2) = T at h hT0 e1 e2 e3
  have h1 : c * T * U ≤ C3 * (T * (2 * y ^ 2 + y * √U)) := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC3)
    have := mul_le_mul_of_nonneg_right e2 hs
    linarith
  have h2 : √U ^ 2 ≤ C3 / c * (2 * y ^ 2 + y * √U) := by
    rw [hsq, div_mul_eq_mul_div, le_div_iff₀ hc]
    refine le_of_mul_le_mul_left ?_ hT0
    linarith
  have h3 := be_quad h2
  rwa [hsq] at h3

private lemma be_VV {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ) :
    ∃ C4 : ℝ, 0 ≤ C4 ∧ ∀ i : ℕ, VV σ i ≤ ENNReal.ofReal (C4 * (2 : ℝ) ^ (-(i : ℝ) * 1.2)) := by
  obtain ⟨C, hC, hex⟩ := exists_varying hK (s := 3.492) (by norm_num) (by norm_num)
  obtain ⟨C3, hC3, hsolve⟩ := be_solve hK hσ hC
  obtain ⟨c, hc, hcomp⟩ := be_comp
  refine ⟨4 * (C3 / (c * (1 / 2))) + (C3 / (c * (1 / 2))) ^ 2, by positivity, fun i ↦ ?_⟩
  obtain ⟨ρ, hfin, hρK, hdom, hm, h1, h2⟩ := hex i
  have hs := hsolve i ρ hρK ⟨hm, h1, h2⟩
  have hlt := VV_lt hσ i
  rw [← ENNReal.ofReal_toReal hlt.ne]
  refine ENNReal.ofReal_le_ofReal (be_num (by positivity) hC3 i ENNReal.toReal_nonneg ?_)
  have hW0 := WW_pos i
  have hB : 0 ≤ C3 * (√(WW i) + WW i * (2 : ℝ) ^ (-(i : ℝ) / 2) * √(VV σ i).toReal +
      WW i * (4 : ℝ)⁻¹ ^ i) := by positivity
  have hA0 : 0 ≤ c * (1 / 2) * (2 : ℝ) ^ (i * 2) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_mul hA0, ENNReal.ofReal_toReal hlt.ne]
  refine le_trans ?_ hs
  unfold VV
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_box 1)] with A hA
  have : IsFiniteMeasure (σ A) := ⟨(hσ.mass_le A).trans_lt ENNReal.one_lt_top⟩
  obtain ⟨F, -, hFs, hF0⟩ := hσ.carrier A
  have hσK : σ A Kᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 fun z hz ↦ (hFs hz).1) hF0
  rw [← ENNReal.ofReal_mul hA0]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
  exact hcomp A hA ρ (σ A) i (1 / 2) (by norm_num) fun q ↦ by
    linarith [hdom (σ A) inferInstance hσK (hσ.frost A) q]

/-- For almost every matrix the projected test has correlation exponent one. -/
private lemma be_one {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ) :
    ∀ᵐ A : Mat 3 2, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      gE t ((σ A).map (PA A)) ((σ A).map (PA A)) ≤ C * t ^ (1 : ℝ) := by
  have : ProbabilityTheory.IsFiniteKernel σ := ⟨⟨1, ENNReal.one_lt_top, hσ.mass_le⟩⟩
  obtain ⟨C4, hC4, hV⟩ := be_VV hK hσ
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2 : ℝ) ^ (-(0.2 : ℝ)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.rpow_pos_of_pos t2 _
  have hq1 : q < 1 := by
    rw [hq]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hbc := vs_bc (μ := volume.restrict (box 3 2 1))
    (fun (i : ℕ) (A : Mat 3 2) ↦ ENNReal.ofReal ((2 : ℝ) ^ i) *
      ENNReal.ofReal (gE ((2 : ℝ)⁻¹ ^ i) ((σ A).map (PA A)) ((σ A).map (PA A))))
    (fun i ↦ (be_meas_E σ (el_half_pos i)).ennreal_ofReal.const_mul _)
    (b := fun i ↦ C4 * q ^ i) ((summable_geometric_of_lt_one hq0.le hq1).mul_left C4)
    (fun i ↦ by positivity) (fun i ↦ by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl (hV i)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [mul_left_comm, hq, ← Real.rpow_mul_natCast t2.le, ← Real.rpow_natCast 2 i,
        ← Real.rpow_add t2]
      congr 2
      ring)
  rw [ae_restrict_iff' (measurableSet_box 1)] at hbc
  filter_upwards [hbc] with A hA
  have : IsFiniteMeasure (σ A) := ⟨(hσ.mass_le A).trans_lt ENNReal.one_lt_top⟩
  by_cases hAb : A ∈ box 3 2 1
  · obtain ⟨CA, hCA, h⟩ := hA hAb
    refine ⟨4 * CA, vs_dyadic zero_le_one hCA fun i ↦ ?_⟩
    have h1 := h i
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hCA] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (el_half_pos i).le
    rw [Real.rpow_one]
    refine le_trans (le_of_eq ?_) h2
    rw [mul_right_comm, vs_two_mul, one_mul]
  · refine ⟨0, fun t _ _ ↦ le_of_eq ?_⟩
    rw [hσ.chart A hAb]
    simp [gE]

/-- For almost every matrix the projected test has every correlation exponent below `1.984`. -/
theorem base_exponent {K : Set (Z 3 2)} (hK : IsCompact K)
    {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} (hσ : TestFamily K 3.492 σ) :
    ∀ᵐ A : Mat 3 2, ∀ β : ℝ, β < 1.984 → ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      gE t ((σ A).map (PA A)) ((σ A).map (PA A)) ≤ C * t ^ β := by
  filter_upwards [be_one hK hσ, varying_source hK (s := 3.492) (by norm_num) (by norm_num)]
    with A h1 h2 β hβ
  have : IsFiniteMeasure (σ A) := ⟨(hσ.mass_le A).trans_lt ENNReal.one_lt_top⟩
  obtain ⟨F, hF, hFs, hF0⟩ := hσ.carrier A
  exact h2 (σ A) F inferInstance hF hFs hF0 (hσ.frost A) 1 (by norm_num) (by norm_num) h1 β
    (by norm_num; linarith)

end KPlane
