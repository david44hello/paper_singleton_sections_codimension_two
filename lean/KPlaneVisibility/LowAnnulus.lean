-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.LALow
public import KPlaneVisibility.LAFew
public import KPlaneVisibility.LATr

/-!
# The annular estimate (Lemma 5.2)

Averaging over hyperplanes in the output space gains a fixed power over Cauchy--Schwarz. Finite differences
of Gaussian pairings over dyadic scales take the place of the Fourier annuli of Lemma 5.2.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k j m : ℕ}

/-- (S3), low part. -/
theorem la_low (hk : 3 ≤ k) (hj : 1 ≤ j) {M : ℕ} (hM : k + j + 1 ≤ M) {d h C R lam : ℝ}
    (h0 : 0 ≤ h) (_hd : (j : ℝ) + 1 < d) (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∃ C' : ℝ, ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))),
      LAData d h C R ρ σ → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ∑ i, ∫⁻ p, ∫⁻ Q, ‖Fwt ((ρ i).map (PA p.1)) (glow M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (j + 1)
          ∂(Measure.compProd volume (σ i)) ≤
            ENNReal.ofReal (C' * r ^ ((d + h - 2 * ((j : ℝ) + 1) + lam) / 2)) := by
  obtain ⟨C', -, hC'⟩ := la_low_scale (d := d) (D := d) (C := laC d C R) (R := R) hk hj hM h0 hl0 hl1
  refine ⟨C', fun N ρ σ hD r hr hr1 ↦ ?_⟩
  have h2 := hC' 1 le_rfl N ρ σ r hr hr1 (hD.scale hr)
  rwa [Real.sqrt_one, mul_one] at h2

/-- (S4), pairs that are dense for few rotations. -/
theorem la_few (hk : 3 ≤ k) (hj : 1 ≤ j) {M : ℕ} (hM : k + j + 1 ≤ M)
    {d h C R del : ℝ} (a : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ (j : ℝ) - 1 / 2) (_hd : (j : ℝ) + 1 < d)
    (hdel : 0 < del) :
    ∃ C' : ℝ, ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))),
      LAData d h C R ρ σ → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ∑ i, ∫⁻ p in (manyD (σ i) a r del)ᶜ,
          ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i)) ≤
            ENNReal.ofReal (C' * r ^ ((d + a - 2 * ((j : ℝ) + 1)) / 2)) +
            ENNReal.ofReal (C' * r ^ ((d + h - 2 * ((j : ℝ) + 1) + del * (1 - h / j)) / 2)) := by
  obtain ⟨C', -, hC'⟩ :=
    la_few_scale (d := d) (D := d) (C := laC d C R) (R := R) hk hj hM a h0 h1 hdel
  refine ⟨C', fun N ρ σ hD r hr hr1 ↦ ?_⟩
  have h2 := hC' 1 le_rfl N ρ σ r hr hr1 (hD.scale hr)
  rwa [Real.sqrt_one, mul_one] at h2

/-! ### Assembly -/

theorem la_finKer' {N : ℕ} {σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))}
    (hD : ∀ A, ∑ i, σ i A univ ≤ 1) (i : Fin N) : ProbabilityTheory.IsFiniteKernel (σ i) :=
  ⟨⟨1, ENNReal.one_lt_top, fun A ↦ (Finset.single_le_sum (f := fun l ↦ σ l A univ)
    (fun _ _ ↦ by simp) (Finset.mem_univ i)).trans (hD A)⟩⟩

theorem la_pt (α : Measure (E (j + 1))) [IsFiniteMeasure α] (M : ℕ) (lam del : ℝ) {r : ℝ}
    (hr : 0 < r) (D : Set (OO j)) (y : E (j + 1))
    (hD : ENNReal.ofReal (r ^ del) ≤ haarO (j + 1) D) :
    ‖Fwt α (gfull M r) y‖ₑ ≤ ENNReal.ofReal (r ^ (-del)) * ∫⁻ Q in D,
      (‖Fwt α (glow M lam r Q) y‖ₑ + ‖Fwt α (gtr M lam r Q) y‖ₑ) ∂haarO (j + 1) := by
  have e1 : ENNReal.ofReal (r ^ (-del)) * ENNReal.ofReal (r ^ del) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc ‖Fwt α (gfull M r) y‖ₑ
      = ENNReal.ofReal (r ^ (-del)) * (‖Fwt α (gfull M r) y‖ₑ * ENNReal.ofReal (r ^ del)) := by
        rw [mul_comm ‖Fwt α (gfull M r) y‖ₑ, ← mul_assoc, e1, one_mul]
    _ ≤ ENNReal.ofReal (r ^ (-del)) * (‖Fwt α (gfull M r) y‖ₑ * haarO (j + 1) D) :=
        mul_le_mul le_rfl (mul_le_mul le_rfl hD (by simp) (by simp)) (by simp) (by simp)
    _ = ENNReal.ofReal (r ^ (-del)) * ∫⁻ _ in D, ‖Fwt α (gfull M r) y‖ₑ ∂haarO (j + 1) := by
        rw [setLIntegral_const]
    _ ≤ _ := by
        refine mul_le_mul le_rfl (lintegral_mono fun Q ↦ ?_) (by simp) (by simp)
        show ‖Fwt α (gfull M r) y‖ₑ ≤
          ‖Fwt α (glow M lam r Q) y‖ₑ + ‖Fwt α (gtr M lam r Q) y‖ₑ
        rw [la_Fwt_split α M lam hr Q y]
        exact enorm_add_le _ _

theorem la_glow_cont (M : ℕ) (lam r : ℝ) :
    Continuous fun q : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E (j + 1) ↦ glow M lam r q.1.2 q.2 := by
  have h1 : Continuous fun q : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E (j + 1) ↦
      ((q.1.2, q.2) : OO j × E (j + 1)) :=
    Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd
  have h2 := (la_cont_slo (j := j) lam r).comp h1
  have h3 := (la_cont_gfull (m := j + 1) M r).comp (continuous_snd :
    Continuous fun q : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E (j + 1) ↦ q.2)
  exact h3.mul h2

theorem la_glow_meas (M : ℕ) (lam r : ℝ) (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ] :
    Measurable fun x : (Mat k (j + 1) × Z k (j + 1)) × OO j ↦
      ‖Fwt (ρ.map (PA x.1.1)) (glow M lam r x.2) (PA x.1.1 x.1.2)‖ₑ :=
  la_meas_F ρ (g := fun q : ((Mat k (j + 1) × Z k (j + 1)) × OO j) × E (j + 1) ↦
      glow M lam r q.1.2 q.2) (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
    (la_glow_cont M lam r)

/-- The elementary part of `la_many`, for arbitrary integrands. -/
theorem la_many_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (P : Measure X) (H : Measure Y)
    [SFinite H] (T : Set X) (hT : MeasurableSet T) (S : X → Set Y) (F : X → ℝ≥0∞) (c : ℝ≥0∞)
    (hc : c ≠ ∞) (f g : X → Y → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (h : ∀ x ∈ T, F x ≤ c * ∫⁻ y in S x, (f x y + g x y) ∂H) :
    ∫⁻ x in T, F x ∂P ≤ c * (∫⁻ x, ∫⁻ y, f x y ∂H ∂P + ∫⁻ x, ∫⁻ y in S x, g x y ∂H ∂P) := by
  have hf1 : ∀ x, Measurable (f x) := fun x ↦ hf.comp measurable_prodMk_left
  have hf2 : Measurable fun x ↦ ∫⁻ y, f x y ∂H := hf.lintegral_prod_right'
  calc ∫⁻ x in T, F x ∂P ≤ ∫⁻ x in T, c * ∫⁻ y in S x, (f x y + g x y) ∂H ∂P :=
        setLIntegral_mono' hT h
    _ ≤ ∫⁻ x, c * ∫⁻ y in S x, (f x y + g x y) ∂H ∂P := setLIntegral_le_lintegral _ _
    _ = c * ∫⁻ x, ∫⁻ y in S x, (f x y + g x y) ∂H ∂P := lintegral_const_mul' _ _ hc
    _ ≤ c * ∫⁻ x, (∫⁻ y, f x y ∂H + ∫⁻ y in S x, g x y ∂H) ∂P := by
        gcongr with x
        rw [lintegral_add_left (hf1 x)]
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by rw [lintegral_add_left hf2]

theorem la_many (M : ℕ) (a lam del : ℝ) {r : ℝ} (hr : 0 < r)
    (ρ : Measure (Z k (j + 1))) [IsFiniteMeasure ρ]
    (σ : ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1)))
    [ProbabilityTheory.IsFiniteKernel σ] :
    ∫⁻ p in manyD σ a r del, ‖Fwt (ρ.map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
        ∂(Measure.compProd volume σ) ≤
      ENNReal.ofReal (r ^ (-del)) *
        (∫⁻ p, ∫⁻ Q, ‖Fwt (ρ.map (PA p.1)) (glow M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (j + 1)
            ∂(Measure.compProd volume σ) +
          ∫⁻ p, ∫⁻ Q in denseQ σ a r p,
            ‖Fwt (ρ.map (PA p.1)) (gtr M lam r Q) (PA p.1 p.2)‖ₑ ∂haarO (j + 1)
            ∂(Measure.compProd volume σ)) := by
  haveI : SFinite (haarO (j + 1)) := by unfold haarO; infer_instance
  exact la_many_aux (Measure.compProd volume σ) (haarO (j + 1)) (manyD σ a r del)
    (la_meas_many σ a r del) (denseQ σ a r) _ _ ENNReal.ofReal_ne_top
    (fun p Q ↦ ‖Fwt (ρ.map (PA p.1)) (glow M lam r Q) (PA p.1 p.2)‖ₑ)
    (fun p Q ↦ ‖Fwt (ρ.map (PA p.1)) (gtr M lam r Q) (PA p.1 p.2)‖ₑ) (la_glow_meas M lam r ρ)
    fun p hp ↦ la_pt (ρ.map (PA p.1)) M lam del hr (denseQ σ a r p) (PA p.1 p.2) hp

theorem la_total (hk : 3 ≤ k) (hj : 1 ≤ j) {M : ℕ} (hM : k + j + 1 ≤ M) {d h C R : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ (j : ℝ) - 1 / 2) (hd : (j : ℝ) + 1 < d)
    (hdh : 2 * ((j : ℝ) + 1) - 2 * gain k j ≤ d + h) :
    ∃ C' : ℝ, ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))),
      LAData d h C R ρ σ → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ∑ i, ∫⁻ p, ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i)) ≤ ENNReal.ofReal (C' * r ^ (3 * gain k j)) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hl0 : 0 < 1 / (64 * (k : ℝ)) := by positivity
  have hl1 : 1 / (64 * (k : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hdel : 0 < 1 / (256 * (k : ℝ)) := by positivity
  obtain ⟨x1, x2, x3, x4⟩ := la_exp hk hj h1 hdh
  obtain ⟨C1, hC1⟩ := la_low (C := C) (R := R) hk hj hM h0 hd hl0 hl1
  obtain ⟨C2, hC2⟩ := la_tr (C := C) (R := R) hk hj hM (h + 1 / 8) h0 h1 hd hl0 hl1
  obtain ⟨C3, hC3⟩ := la_few (C := C) (R := R) hk hj hM (h + 1 / 8) h0 h1 hd hdel
  refine ⟨|C1| + |C2| + (|C3| + |C3|), fun N ρ σ hD r hr hr1 ↦ ?_⟩
  have hq : 0 ≤ r ^ (3 * gain k j) := Real.rpow_nonneg hr.le _
  have hsplit : ∀ i, ∫⁻ p, ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
      ∂(Measure.compProd volume (σ i)) ≤
      ENNReal.ofReal (r ^ (-(1 / (256 * (k : ℝ))))) *
        (∫⁻ p, ∫⁻ Q, ‖Fwt ((ρ i).map (PA p.1)) (glow M (1 / (64 * (k : ℝ))) r Q)
              (PA p.1 p.2)‖ₑ ∂haarO (j + 1) ∂(Measure.compProd volume (σ i)) +
          ∫⁻ p, ∫⁻ Q in denseQ (σ i) (h + 1 / 8) r p,
            ‖Fwt ((ρ i).map (PA p.1)) (gtr M (1 / (64 * (k : ℝ))) r Q) (PA p.1 p.2)‖ₑ
              ∂haarO (j + 1) ∂(Measure.compProd volume (σ i))) +
        ∫⁻ p in (manyD (σ i) (h + 1 / 8) r (1 / (256 * (k : ℝ))))ᶜ,
          ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ
            ∂(Measure.compProd volume (σ i)) := by
    intro i
    haveI := hD.fin i
    haveI := la_finKer' hD.mass i
    have hu := lintegral_union_le (μ := Measure.compProd volume (σ i))
      (fun p ↦ ‖Fwt ((ρ i).map (PA p.1)) (gfull M r) (PA p.1 p.2)‖ₑ)
      (manyD (σ i) (h + 1 / 8) r (1 / (256 * (k : ℝ))))
      (manyD (σ i) (h + 1 / 8) r (1 / (256 * (k : ℝ))))ᶜ
    rw [Set.union_compl_self, Measure.restrict_univ] at hu
    exact hu.trans (add_le_add (la_many M _ _ _ hr (ρ i) (σ i)) le_rfl)
  refine (Finset.sum_le_sum fun i _ ↦ hsplit i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  have b1 := la_term hr hr1 (del := 1 / (256 * (k : ℝ))) x1 C1
  have b2 := la_term hr hr1 (del := 1 / (256 * (k : ℝ))) x2 C2
  have b3 := la_term hr hr1 (del := 0) (x3.trans_eq (sub_zero _).symm) C3
  have b4 := la_term hr hr1 (del := 0) (x4.trans_eq (sub_zero _).symm) C3
  rw [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at b3 b4
  calc _ ≤ ENNReal.ofReal (r ^ (-(1 / (256 * (k : ℝ))))) *
        (ENNReal.ofReal (C1 * r ^ ((d + h - 2 * ((j : ℝ) + 1) + 1 / (64 * (k : ℝ))) / 2)) +
          ENNReal.ofReal (C2 * r ^ ((h + d - ((j : ℝ) + 1) - 1 - k * (1 / (64 * (k : ℝ))) -
            ((j : ℝ) + (h + 1 / 8)) / 2) / 2))) +
        (ENNReal.ofReal (|C3| * r ^ (3 * gain k j)) +
          ENNReal.ofReal (|C3| * r ^ (3 * gain k j))) :=
        add_le_add (mul_le_mul le_rfl (add_le_add (hC1 N ρ σ hD r hr hr1) (hC2 N ρ σ hD r hr hr1))
          (by simp) (by simp)) ((hC3 N ρ σ hD r hr hr1).trans (add_le_add b3 b4))
    _ ≤ (ENNReal.ofReal (|C1| * r ^ (3 * gain k j)) +
          ENNReal.ofReal (|C2| * r ^ (3 * gain k j))) +
        (ENNReal.ofReal (|C3| * r ^ (3 * gain k j)) +
          ENNReal.ofReal (|C3| * r ^ (3 * gain k j))) := by
        rw [mul_add]
        exact add_le_add (add_le_add b1 b2) le_rfl
    _ = _ := by
        have p1 := mul_nonneg (abs_nonneg C1) hq
        have p2 := mul_nonneg (abs_nonneg C2) hq
        have p3 := mul_nonneg (abs_nonneg C3) hq
        rw [← ENNReal.ofReal_add p1 p2, ← ENNReal.ofReal_add p3 p3,
          ← ENNReal.ofReal_add (add_nonneg p1 p2) (add_nonneg p3 p3)]
        congr 1
        ring

/-- The estimate that takes the place of **Lemma 5.2**, in the case `L = 0`. For finitely many pieces of the
source and of the tests it bounds the finite differences of the Gaussian pairings over dyadic scales. -/
theorem low_annulus (hk : 3 ≤ k) (hj : 1 ≤ j) {M : ℕ} (hM : k + j + 1 ≤ M) {d h C R : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ (j : ℝ) - 1 / 2) (hd : (j : ℝ) + 1 < d)
    (hdh : 2 * ((j : ℝ) + 1) - 2 * gain k j ≤ d + h) :
    ∃ C' : ℝ, ∀ (N : ℕ) (ρ : Fin N → Measure (Z k (j + 1)))
      (σ : Fin N → ProbabilityTheory.Kernel (Mat k (j + 1)) (Z k (j + 1))),
      (∀ i, IsFiniteMeasure (ρ i)) → Frost (∑ i, ρ i) d C →
      (∀ i, ρ i (Metric.closedBall 0 R)ᶜ = 0) → (∀ A, ∑ i, σ i A univ ≤ 1) →
      (∀ i A, σ i A (Metric.closedBall 0 R)ᶜ = 0) → (∀ i A, A ∉ box k (j + 1) 1 → σ i A = 0) →
      (∀ A, Frost ((∑ i, σ i A).map (PA A)) h C) → ∀ i₀ : ℕ,
        ∑ i, ∫⁻ A, ENNReal.ofReal |dop M (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) ((ρ i).map (PA A))
          ((σ i A).map (PA A))) i₀| ≤ ENNReal.ofReal (C' * (2 : ℝ) ^ (-(i₀ : ℝ) * (3 * gain k j))) := by
  obtain ⟨Ct, hCt⟩ := la_total (C := C) (R := R) hk hj hM h0 h1 hd hdh
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ‖(((2 * Real.pi) ^ (-((j + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; exact norm_nonneg _
  refine ⟨K * Ct, fun N ρ σ a1 a2 a3 a4 a5 a6 a7 i₀ ↦ ?_⟩
  have hD : LAData d h C R ρ σ := ⟨a1, a2, a3, a4, a5, a6, a7⟩
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i₀ := by positivity
  have hr1 : (2 : ℝ)⁻¹ ^ i₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have er : ((2 : ℝ)⁻¹ ^ i₀) ^ (3 * gain k j) = (2 : ℝ) ^ (-(i₀ : ℝ) * (3 * gain k j)) := by
    have e2 : (2 : ℝ)⁻¹ ^ i₀ = (2 : ℝ) ^ (-(i₀ : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    rw [e2, ← Real.rpow_mul (by norm_num)]
  have hi : ∀ i, ∫⁻ A, ENNReal.ofReal |dop M (fun p ↦ J ((2 : ℝ)⁻¹ ^ p) ((ρ i).map (PA A))
      ((σ i A).map (PA A))) i₀| ≤ ENNReal.ofReal K *
        ∫⁻ p, ‖Fwt ((ρ i).map (PA p.1)) (gfull M ((2 : ℝ)⁻¹ ^ i₀)) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i)) := by
    intro i
    haveI := hD.fin i
    haveI := la_finKer' hD.mass i
    have hm : Measurable fun p : Mat k (j + 1) × Z k (j + 1) ↦
        ‖Fwt ((ρ i).map (PA p.1)) (gfull M ((2 : ℝ)⁻¹ ^ i₀)) (PA p.1 p.2)‖ₑ :=
      la_meas_F (ρ i) (g := fun q : (Mat k (j + 1) × Z k (j + 1)) × E (j + 1) ↦
        gfull M ((2 : ℝ)⁻¹ ^ i₀) q.2) continuous_fst continuous_snd
        ((la_cont_gfull M _).comp continuous_snd)
    rw [Measure.lintegral_compProd hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun A ↦ ?_
    rw [hK]
    exact la_point M (ρ i) (σ i A) A i₀
  calc _ ≤ ∑ i, ENNReal.ofReal K *
        ∫⁻ p, ‖Fwt ((ρ i).map (PA p.1)) (gfull M ((2 : ℝ)⁻¹ ^ i₀)) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i)) := Finset.sum_le_sum fun i _ ↦ hi i
    _ = ENNReal.ofReal K * ∑ i,
        ∫⁻ p, ‖Fwt ((ρ i).map (PA p.1)) (gfull M ((2 : ℝ)⁻¹ ^ i₀)) (PA p.1 p.2)‖ₑ
          ∂(Measure.compProd volume (σ i)) := by rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (Ct * ((2 : ℝ)⁻¹ ^ i₀) ^ (3 * gain k j)) :=
        mul_le_mul le_rfl (hCt N ρ σ hD _ hr hr1) (by simp) (by simp)
    _ = _ := by rw [← ENNReal.ofReal_mul hK0, er, mul_assoc]

end KPlane
