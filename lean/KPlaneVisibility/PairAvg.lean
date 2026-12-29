-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.SourceAE
public import KPlaneVisibility.Pairing
public import KPlaneVisibility.SeqSolve
public import KPlaneVisibility.Annulus

/-!
# The averaged pairing bound

The Gaussian pairing estimate with constants that do not depend on the source and the tests, averaged over
the matrices.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-! ### Continuity and measurability of `PA` -/

private def eMat (i : Fin m) (j : Fin k) : Mat k m :=
  fun r c ↦ if r = i ∧ c = j then 1 else 0

private lemma mat_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Mat k m)
    (i : Fin m) (j : Fin k) :
    (∑ c ∈ s, f c) i j = ∑ c ∈ s, f c i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a i j + ·) ih

private instance instSecondCountableTopologyMat (k m : ℕ) :
    SecondCountableTopology (Mat k m) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

private instance instOpensMeasurableSpaceMat (k m : ℕ) :
    OpensMeasurableSpace (Mat k m) :=
  inferInstanceAs (OpensMeasurableSpace (Fin m → Fin k → ℝ))

private lemma continuous_mat_entry (i : Fin m) (j : Fin k) :
    Continuous (fun A : Mat k m ↦ A i j) := by
  change Continuous (fun A : Fin m → Fin k → ℝ ↦ A i j)
  exact (continuous_apply j).comp (continuous_apply i)

private lemma continuous_sum {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι)
    {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lin_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → E k →ₗ[ℝ] E m) (x : E k) :
    (∑ c ∈ s, f c) x = ∑ c ∈ s, f c x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearMap.add_apply, ih]

private lemma mat_eq_sum_eMat (A : Mat k m) :
    A = ∑ i : Fin m, ∑ j : Fin k, A i j • eMat i j := by
  ext r c
  rw [mat_sum_apply, Finset.sum_eq_single r]
  · rw [mat_sum_apply, Finset.sum_eq_single c]
    · change A r c = A r c * (if r = r ∧ c = c then 1 else 0)
      simp
    · intro j _ hjc
      change A r j * (if r = r ∧ c = j then 1 else 0) = 0
      simp [hjc.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · intro i _ hir
    rw [mat_sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    change A i j * (if r = i ∧ c = j then 1 else 0) = 0
    simp [hir.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma continuous_PA_prod :
    Continuous (fun p : Mat k m × Z k m ↦ PA p.1 p.2) := by
  have hlin : Continuous (fun p : Mat k m × E k ↦ Matrix.toEuclideanLin p.1 p.2) := by
    have heq : (fun p : Mat k m × E k ↦ Matrix.toEuclideanLin p.1 p.2) =
        fun p ↦ ∑ i : Fin m, ∑ j : Fin k,
          p.1 i j • Matrix.toEuclideanLin (eMat i j) p.2 := by
      funext p
      conv_lhs => rw [mat_eq_sum_eMat p.1]
      simp only [map_sum, map_smul]
      rw [lin_sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lin_sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact LinearMap.smul_apply _ _ _
    rw [heq]
    refine continuous_sum Finset.univ fun i _ ↦ continuous_sum Finset.univ fun j _ ↦ ?_
    exact ((continuous_mat_entry i j).comp
        (continuous_fst : Continuous (Prod.fst : Mat k m × E k → Mat k m))).smul
      ((LinearMap.continuous_of_finiteDimensional
        (Matrix.toEuclideanLin (eMat i j))).comp
        (continuous_snd : Continuous (Prod.snd : Mat k m × E k → E k)))
  exact continuous_snd.snd.sub (hlin.comp (continuous_fst.prodMk continuous_snd.fst))

private lemma continuous_PA_single (A : Mat k m) : Continuous (PA A) :=
  continuous_PA_prod.comp (continuous_const.prodMk continuous_id)

/-! ### Covering closed balls by smaller balls -/

private lemma norm_le_of_coord_le {n : ℕ} {v : E n} {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ i : Fin n, |v i| ≤ δ) : ‖v‖ ≤ ((n : ℝ) + 1) * δ := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * δ ^ 2 := by
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        ≤ ∑ _i : Fin n, δ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi : ‖v i‖ ≤ δ := by simpa [Real.norm_eq_abs] using hv i
          nlinarith [norm_nonneg (v i)]
      _ = (n : ℝ) * δ ^ 2 := by simp
      _ ≤ ((n : ℝ) + 1) ^ 2 * δ ^ 2 := by
          have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact mul_le_mul_of_nonneg_right hn (sq_nonneg δ)
  calc √(∑ i : Fin n, ‖v i‖ ^ 2)
      ≤ √(((n : ℝ) + 1) ^ 2 * δ ^ 2) := Real.sqrt_le_sqrt h1
    _ = √((((n : ℝ) + 1) * δ) ^ 2) := by ring_nf
    _ = ((n : ℝ) + 1) * δ := Real.sqrt_sq (by positivity)

private lemma cover_E (n : ℕ) (x : E n) {r : ℝ} (hr : 0 < r) (L : ℕ) (hL : 1 ≤ L) :
    ∃ s : Finset (E n),
      (s.card : ℝ) ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ n * (L : ℝ) ^ n ∧
      Metric.closedBall x ((L : ℝ) * r) ⊆ ⋃ y ∈ s, Metric.closedBall y r := by
  classical
  let δ : ℝ := r / ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  let N : ℕ := L * (n + 1)
  let grid : Finset (Fin n → ℤ) :=
    Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
  let center : (Fin n → ℤ) → E n := fun q ↦ x + WithLp.toLp 2 (fun i ↦ (q i : ℝ) * δ)
  refine ⟨grid.image center, ?_, ?_⟩
  · have hcard : (grid.image center).card ≤ grid.card := Finset.card_image_le
    have hgrid : grid.card = (2 * N + 1) ^ n := by
      rw [Fintype.card_piFinset]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Int.card_Icc]
      have hIcc : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by omega
      rw [hIcc, Int.toNat_natCast]
    have hbd : 2 * N + 1 ≤ (2 * (n + 1) + 1) * L := by
      dsimp [N]
      nlinarith
    have hpow : (2 * N + 1) ^ n ≤ ((2 * (n + 1) + 1) * L) ^ n := Nat.pow_le_pow_left hbd n
    have hle : (grid.image center).card ≤ (2 * (n + 1) + 1) ^ n * L ^ n := by
      calc (grid.image center).card
          ≤ grid.card := hcard
        _ = (2 * N + 1) ^ n := hgrid
        _ ≤ ((2 * (n + 1) + 1) * L) ^ n := hpow
        _ = (2 * (n + 1) + 1) ^ n * L ^ n := Nat.mul_pow _ _ _
    exact_mod_cast hle
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    let q : Fin n → ℤ := fun i ↦ ⌊(y i - x i) / δ⌋
    have hq : q ∈ grid := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hcoord : |y i - x i| ≤ (L : ℝ) * r := by
        have h1 : ‖(y - x) i‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using h1.trans hy
      have hdiv : |(y i - x i) / δ| ≤ (N : ℝ) := by
        rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
        have hN : (N : ℝ) * δ = (L : ℝ) * r := by
          dsimp [N, δ]
          push_cast
          field_simp
        linarith
      rw [abs_le] at hdiv
      constructor
      · exact Int.le_floor.mpr (by exact_mod_cast hdiv.1)
      · exact_mod_cast (Int.floor_le ((y i - x i) / δ)).trans hdiv.2
    refine Set.mem_iUnion₂.mpr ⟨center q, Finset.mem_image_of_mem center hq, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hstep : ‖y - center q‖ ≤ ((n : ℝ) + 1) * δ := by
      apply norm_le_of_coord_le hδ.le
      intro i
      have h1 : (y - center q) i = ((y i - x i) / δ - (q i : ℝ)) * δ := by
        have h2 : (center q) i = x i + (q i : ℝ) * δ := by simp [center]
        rw [PiLp.sub_apply, h2]
        field_simp [hδ.ne']
        ring
      rw [h1, abs_mul, abs_of_pos hδ]
      have hfl1 : 0 ≤ (y i - x i) / δ - (q i : ℝ) :=
        sub_nonneg.mpr (Int.floor_le _)
      have hfl2 : (y i - x i) / δ - (q i : ℝ) ≤ 1 := by
        linarith [Int.lt_floor_add_one ((y i - x i) / δ)]
      rw [abs_of_nonneg hfl1]
      nlinarith
    have hmul : ((n : ℝ) + 1) * δ = r := by
      dsimp [δ]; field_simp
    linarith

private lemma cover_Z (k m : ℕ) (z : Z k m) {r : ℝ} (hr : 0 < r) (L : ℕ) (hL : 1 ≤ L) :
    ∃ s : Finset (Z k m),
      (s.card : ℝ) ≤ (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m) *
        (L : ℝ) ^ (k + m) ∧
      Metric.closedBall z ((L : ℝ) * r) ⊆ ⋃ w ∈ s, Metric.closedBall w r := by
  obtain ⟨s₁, hs₁_card, hs₁_cov⟩ := cover_E k z.1 hr L hL
  obtain ⟨s₂, hs₂_card, hs₂_cov⟩ := cover_E m z.2 hr L hL
  refine ⟨s₁ ×ˢ s₂, ?_, ?_⟩
  · rw [Finset.card_product, Nat.cast_mul]
    calc (s₁.card : ℝ) * (s₂.card : ℝ)
        ≤ (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * (L : ℝ) ^ k) *
            (((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m * (L : ℝ) ^ m) :=
          mul_le_mul hs₁_card hs₂_card (Nat.cast_nonneg _) (by positivity)
      _ = (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m) *
            (L : ℝ) ^ (k + m) := by rw [pow_add]; ring
  · intro w hw
    simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hw
    obtain ⟨u, hu, hwu⟩ := Set.mem_iUnion₂.mp (hs₁_cov hw.1)
    obtain ⟨v, hv, hwv⟩ := Set.mem_iUnion₂.mp (hs₂_cov hw.2)
    refine Set.mem_iUnion₂.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
    simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨hwu, hwv⟩

/-! ### Shell summation for Gaussian energies -/

private lemma ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  by_cases hf : Integrable f ν
  · rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0)]
  · rw [integral_undef hf, ENNReal.ofReal_zero]
    exact zero_le

private noncomputable def shellConst (c : ℝ) (D : ℕ) : ℝ :=
  Real.exp (c / 2) / (c / (2 * ((D : ℝ) + 1))) ^ D * (1 - Real.exp (-(c / 2)))⁻¹

private lemma shellConst_nonneg {c : ℝ} (hc : 0 < c) (D : ℕ) : 0 ≤ shellConst c D := by
  unfold shellConst
  have hq : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsub : 0 < 1 - Real.exp (-(c / 2)) := sub_pos.mpr hq
  positivity

private lemma shell_lintegral_le {X : Type*} [SeminormedAddCommGroup X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : Measure X) {c t C₀ B : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) (D : ℕ) (x : X)
    (hball : ∀ L : ℕ, ν (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)) ≤
      ENNReal.ofReal (C₀ * ((L + 1 : ℕ) : ℝ) ^ D * B)) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-c * ‖x - y‖ ^ 2 / t ^ 2)) ∂ν ≤
      ENNReal.ofReal (shellConst c D * C₀ * B) := by
  let α : ℝ := c / (2 * ((D : ℝ) + 1))
  have hα : 0 < α := div_pos hc (by positivity)
  let K : ℝ := Real.exp (c / 2) / α ^ D
  have hK : 0 ≤ K := by positivity
  let q : ℝ := Real.exp (-(c / 2))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_bd : ∀ L : ℕ,
      Real.exp (-c * (L : ℝ) ^ 2) * ((L + 1 : ℕ) : ℝ) ^ D ≤ K * q ^ L := by
    intro L
    have hLsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      rcases L with _ | L
      · simp
      · push_cast; nlinarith
    have h1 : Real.exp (-c * (L : ℝ) ^ 2) ≤ Real.exp (-c * (L : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : α * ((L + 1 : ℕ) : ℝ) ≤ Real.exp (α * ((L + 1 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (α * ((L + 1 : ℕ) : ℝ))]
    have h3 : α ^ D * ((L + 1 : ℕ) : ℝ) ^ D ≤
        Real.exp ((D : ℝ) * (α * ((L + 1 : ℕ) : ℝ))) := by
      calc α ^ D * ((L + 1 : ℕ) : ℝ) ^ D
          = (α * ((L + 1 : ℕ) : ℝ)) ^ D := (mul_pow _ _ _).symm
        _ ≤ (Real.exp (α * ((L + 1 : ℕ) : ℝ))) ^ D :=
            pow_le_pow_left₀ (by positivity) h2 D
        _ = Real.exp ((D : ℝ) * (α * ((L + 1 : ℕ) : ℝ))) := (Real.exp_nat_mul D _).symm
    have hDα : (D : ℝ) * α ≤ c / 2 := by
      dsimp [α]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : (D : ℝ) * (α * ((L + 1 : ℕ) : ℝ)) ≤ c / 2 + (c / 2) * (L : ℝ) := by
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hL0 : 0 ≤ (L : ℝ) + 1 := by positivity
      have hmul : (D : ℝ) * α * ((L : ℝ) + 1) ≤ (c / 2) * ((L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hDα hL0
      linarith
    have h5 : Real.exp ((D : ℝ) * (α * ((L + 1 : ℕ) : ℝ))) ≤
        Real.exp (c / 2) * Real.exp ((c / 2) * (L : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr h4
    have h6 : Real.exp (-c * (L : ℝ)) * (α ^ D * ((L + 1 : ℕ) : ℝ) ^ D) ≤
        Real.exp (c / 2) * q ^ L := by
      calc Real.exp (-c * (L : ℝ)) * (α ^ D * ((L + 1 : ℕ) : ℝ) ^ D)
          ≤ Real.exp (-c * (L : ℝ)) * (Real.exp (c / 2) * Real.exp ((c / 2) * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left (h3.trans h5) (Real.exp_pos _).le
        _ = Real.exp (c / 2) * (Real.exp (-c * (L : ℝ)) * Real.exp ((c / 2) * (L : ℝ))) := by
            ring
        _ = Real.exp (c / 2) * Real.exp ((L : ℝ) * (-(c / 2))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = Real.exp (c / 2) * q ^ L := by
            rw [Real.exp_nat_mul]
    have h7 : α ^ D * (Real.exp (-c * (L : ℝ) ^ 2) * ((L + 1 : ℕ) : ℝ) ^ D) ≤
        Real.exp (c / 2) * q ^ L := by
      calc α ^ D * (Real.exp (-c * (L : ℝ) ^ 2) * ((L + 1 : ℕ) : ℝ) ^ D)
          = Real.exp (-c * (L : ℝ) ^ 2) * (α ^ D * ((L + 1 : ℕ) : ℝ) ^ D) := by ring
        _ ≤ Real.exp (-c * (L : ℝ)) * (α ^ D * ((L + 1 : ℕ) : ℝ) ^ D) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ Real.exp (c / 2) * q ^ L := h6
    have hαD : 0 < α ^ D := pow_pos hα D
    rw [show K * q ^ L = Real.exp (c / 2) * q ^ L / α ^ D by dsimp [K]; ring]
    exact (le_div_iff₀ hαD).mpr (by linarith)
  have hpt : ∀ y : X, ENNReal.ofReal (Real.exp (-c * ‖x - y‖ ^ 2 / t ^ 2)) ≤
      ∑' L : ℕ, (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)).indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2))) y := by
    intro y
    let L : ℕ := ⌊‖x - y‖ / t⌋₊
    have hy : y ∈ Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t) := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      have hlt : ‖x - y‖ / t < (L : ℝ) + 1 := Nat.lt_floor_add_one (‖x - y‖ / t)
      have hmul : ‖x - y‖ < ((L : ℝ) + 1) * t := (div_lt_iff₀ ht).mp hlt
      push_cast
      linarith
    have hle_exp : -c * ‖x - y‖ ^ 2 / t ^ 2 ≤ -c * (L : ℝ) ^ 2 := by
      have hfl : (L : ℝ) ≤ ‖x - y‖ / t := Nat.floor_le (div_nonneg (norm_nonneg _) ht.le)
      have hsq : (L : ℝ) ^ 2 ≤ (‖x - y‖ / t) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg L) hfl 2
      rw [div_pow] at hsq
      have hmul : -c * (‖x - y‖ ^ 2 / t ^ 2) ≤ -c * (L : ℝ) ^ 2 := by nlinarith
      linarith [mul_div_assoc (-c) (‖x - y‖ ^ 2) (t ^ 2)]
    calc ENNReal.ofReal (Real.exp (-c * ‖x - y‖ ^ 2 / t ^ 2))
        ≤ ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2)) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle_exp)
      _ = (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2))) y := by
          rw [Set.indicator_of_mem hy]
      _ ≤ ∑' M : ℕ, (Metric.closedBall x (((M + 1 : ℕ) : ℝ) * t)).indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (M : ℝ) ^ 2))) y := by
          let g : ℕ → ℝ≥0∞ := fun M ↦
            (Metric.closedBall x (((M + 1 : ℕ) : ℝ) * t)).indicator
              (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (M : ℝ) ^ 2))) y
          change g L ≤ ∑' M : ℕ, g M
          exact ENNReal.le_tsum L
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (-c * ‖x - y‖ ^ 2 / t ^ 2)) ∂ν
      ≤ ∫⁻ y, ∑' L : ℕ, (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2))) y ∂ν :=
        lintegral_mono hpt
    _ = ∑' L : ℕ, ∫⁻ y, (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2))) y ∂ν :=
        lintegral_tsum fun L ↦
          (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable
    _ = ∑' L : ℕ, ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2)) *
          ν (Metric.closedBall x (((L + 1 : ℕ) : ℝ) * t)) := by
        congr 1; ext L
        rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    _ ≤ ∑' L : ℕ, ENNReal.ofReal (Real.exp (-c * (L : ℝ) ^ 2)) *
          ENNReal.ofReal (C₀ * ((L + 1 : ℕ) : ℝ) ^ D * B) :=
        ENNReal.tsum_le_tsum fun L ↦ mul_le_mul' le_rfl (hball L)
    _ ≤ ∑' L : ℕ, ENNReal.ofReal (K * C₀ * B) * (ENNReal.ofReal q) ^ L := by
        apply ENNReal.tsum_le_tsum; intro L
        rw [← ENNReal.ofReal_pow hq0.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * C₀ * B)]
        apply ENNReal.ofReal_le_ofReal
        have hKL := hexp_bd L
        have hCB : 0 ≤ C₀ * B := mul_nonneg hC₀ hB
        calc Real.exp (-c * (L : ℝ) ^ 2) * (C₀ * ((L + 1 : ℕ) : ℝ) ^ D * B)
            = (Real.exp (-c * (L : ℝ) ^ 2) * ((L + 1 : ℕ) : ℝ) ^ D) * (C₀ * B) := by ring
          _ ≤ (K * q ^ L) * (C₀ * B) := mul_le_mul_of_nonneg_right hKL hCB
          _ = K * C₀ * B * q ^ L := by ring
    _ = ENNReal.ofReal (K * C₀ * B) * ∑' L : ℕ, (ENNReal.ofReal q) ^ L :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (K * C₀ * B) * (1 - ENNReal.ofReal q)⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (shellConst c D * C₀ * B) := by
        have hsub : 1 - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq0.le]
        rw [hsub, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq1),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [shellConst, K, α, q]
        ring

private lemma gZ_le_of_ball {c t W B : ℝ} (hc : 0 < c) (ht : 0 < t) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (μ : Measure (Z k m)) (hμ_univ : μ univ ≤ ENNReal.ofReal W)
    (hball : ∀ z : Z k m, μ (Metric.closedBall z t) ≤ ENNReal.ofReal B) :
    gZ c t μ ≤
      (shellConst c (k + m) *
        (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m) * W) * B := by
  let C_Z : ℝ := ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m
  have hC_Z : 0 ≤ C_Z := by positivity
  have hshell_ball : ∀ z : Z k m, ∀ L : ℕ,
      μ (Metric.closedBall z (((L + 1 : ℕ) : ℝ) * t)) ≤
        ENNReal.ofReal (C_Z * ((L + 1 : ℕ) : ℝ) ^ (k + m) * B) := by
    intro z L
    obtain ⟨s, hs_card, hs_cov⟩ := cover_Z k m z ht (L + 1) (Nat.succ_pos L)
    calc μ (Metric.closedBall z (((L + 1 : ℕ) : ℝ) * t))
        ≤ μ (⋃ w ∈ s, Metric.closedBall w t) := measure_mono hs_cov
      _ ≤ ∑ w ∈ s, μ (Metric.closedBall w t) := measure_biUnion_finset_le s _
      _ ≤ ∑ _w ∈ s, ENNReal.ofReal B := Finset.sum_le_sum fun w _ ↦ hball w
      _ = (s.card : ℝ≥0∞) * ENNReal.ofReal B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((s.card : ℝ) * B) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C_Z * ((L + 1 : ℕ) : ℝ) ^ (k + m) * B) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs_card hB)
  have h_enn : ENNReal.ofReal (gZ c t μ) ≤
      ENNReal.ofReal ((shellConst c (k + m) * C_Z * W) * B) := by
    calc ENNReal.ofReal (gZ c t μ)
        ≤ ∫⁻ z, ENNReal.ofReal (∫ w, Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2) ∂μ) ∂μ :=
          ofReal_integral_le_lintegral μ _ (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂μ ∂μ :=
          lintegral_mono fun z ↦ ofReal_integral_le_lintegral μ _ (fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ _z, ENNReal.ofReal (shellConst c (k + m) * C_Z * B) ∂μ :=
          lintegral_mono fun z ↦ shell_lintegral_le μ hc ht hC_Z hB (k + m) z (hshell_ball z)
      _ = ENNReal.ofReal (shellConst c (k + m) * C_Z * B) * μ univ := lintegral_const _
      _ ≤ ENNReal.ofReal (shellConst c (k + m) * C_Z * B) * ENNReal.ofReal W :=
          mul_le_mul' le_rfl hμ_univ
      _ = ENNReal.ofReal ((shellConst c (k + m) * C_Z * W) * B) := by
          have hsc : 0 ≤ shellConst c (k + m) := shellConst_nonneg hc (k + m)
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hsc : 0 ≤ shellConst c (k + m) := shellConst_nonneg hc (k + m)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn

private lemma gE_le_of_ball {t W B : ℝ} (ht : 0 < t) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (ν : Measure (E m)) (hν_univ : ν univ ≤ ENNReal.ofReal W)
    (hball : ∀ p : E m, ν (Metric.closedBall p t) ≤ ENNReal.ofReal B) :
    gE t ν ν ≤ (shellConst (1 / 2) m * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m * W) * B := by
  let C_E : ℝ := ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m
  have hC_E : 0 ≤ C_E := by positivity
  have hshell_ball : ∀ p : E m, ∀ L : ℕ,
      ν (Metric.closedBall p (((L + 1 : ℕ) : ℝ) * t)) ≤
        ENNReal.ofReal (C_E * ((L + 1 : ℕ) : ℝ) ^ m * B) := by
    intro p L
    obtain ⟨s, hs_card, hs_cov⟩ := cover_E m p ht (L + 1) (Nat.succ_pos L)
    calc ν (Metric.closedBall p (((L + 1 : ℕ) : ℝ) * t))
        ≤ ν (⋃ q ∈ s, Metric.closedBall q t) := measure_mono hs_cov
      _ ≤ ∑ q ∈ s, ν (Metric.closedBall q t) := measure_biUnion_finset_le s _
      _ ≤ ∑ _q ∈ s, ENNReal.ofReal B := Finset.sum_le_sum fun q _ ↦ hball q
      _ = (s.card : ℝ≥0∞) * ENNReal.ofReal B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((s.card : ℝ) * B) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C_E * ((L + 1 : ℕ) : ℝ) ^ m * B) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs_card hB)
  have h_enn : ENNReal.ofReal (gE t ν ν) ≤
      ENNReal.ofReal ((shellConst (1 / 2) m * C_E * W) * B) := by
    calc ENNReal.ofReal (gE t ν ν)
        ≤ ∫⁻ x, ENNReal.ofReal (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν) ∂ν :=
          ofReal_integral_le_lintegral ν _ (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂ν ∂ν :=
          lintegral_mono fun x ↦ ofReal_integral_le_lintegral ν _ (fun _ ↦ (Real.exp_pos _).le)
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2) * ‖x - y‖ ^ 2 / t ^ 2)) ∂ν ∂ν := by
          congr 1; ext x; congr 1; ext y; congr 2; ring
      _ ≤ ∫⁻ _x, ENNReal.ofReal (shellConst (1 / 2) m * C_E * B) ∂ν :=
          lintegral_mono fun x ↦
            shell_lintegral_le ν (by norm_num : (0 : ℝ) < 1 / 2) ht hC_E hB m x (hshell_ball x)
      _ = ENNReal.ofReal (shellConst (1 / 2) m * C_E * B) * ν univ := lintegral_const _
      _ ≤ ENNReal.ofReal (shellConst (1 / 2) m * C_E * B) * ENNReal.ofReal W :=
          mul_le_mul' le_rfl hν_univ
      _ = ENNReal.ofReal ((shellConst (1 / 2) m * C_E * W) * B) := by
          have hsc : 0 ≤ shellConst (1 / 2) m := shellConst_nonneg (by norm_num) m
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hsc : 0 ≤ shellConst (1 / 2) m := shellConst_nonneg (by norm_num) m
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn

private lemma gE_le_of_frost (ν : Measure (E m)) {W β P t : ℝ}
    (hν_univ : ν univ ≤ ENNReal.ofReal W) (hW : 0 ≤ W)
    (hβ0 : 0 ≤ β) (hβm : β ≤ m) (hFrost : Frost ν β P) (ht : 0 < t) :
    gE t ν ν ≤ (shellConst (1 / 2) m * max P 0 * W) * t ^ β := by
  have hP0 : 0 ≤ max P 0 := le_max_right P 0
  have htβ : 0 ≤ t ^ β := Real.rpow_nonneg ht.le β
  have hshell_ball : ∀ p : E m, ∀ L : ℕ,
      ν (Metric.closedBall p (((L + 1 : ℕ) : ℝ) * t)) ≤
        ENNReal.ofReal (max P 0 * ((L + 1 : ℕ) : ℝ) ^ m * t ^ β) := by
    intro p L
    have hL1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L
    have hrad : 0 < ((L + 1 : ℕ) : ℝ) * t := by positivity
    calc ν (Metric.closedBall p (((L + 1 : ℕ) : ℝ) * t))
        ≤ ENNReal.ofReal (P * (((L + 1 : ℕ) : ℝ) * t) ^ β) := hFrost p _ hrad
      _ = ENNReal.ofReal (P * (((L + 1 : ℕ) : ℝ) ^ β * t ^ β)) := by
          rw [Real.mul_rpow (by positivity) ht.le]
      _ ≤ ENNReal.ofReal (max P 0 * ((L + 1 : ℕ) : ℝ) ^ m * t ^ β) := by
          apply ENNReal.ofReal_le_ofReal
          have hpow : ((L + 1 : ℕ) : ℝ) ^ β ≤ ((L + 1 : ℕ) : ℝ) ^ m := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hL1 hβm
          have h1 : P * (((L + 1 : ℕ) : ℝ) ^ β * t ^ β) ≤
              max P 0 * (((L + 1 : ℕ) : ℝ) ^ β * t ^ β) :=
            mul_le_mul_of_nonneg_right (le_max_left P 0) (by positivity)
          have h2 : max P 0 * (((L + 1 : ℕ) : ℝ) ^ β * t ^ β) ≤
              max P 0 * (((L + 1 : ℕ) : ℝ) ^ m * t ^ β) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow htβ) hP0
          linarith
  have h_enn : ENNReal.ofReal (gE t ν ν) ≤
      ENNReal.ofReal ((shellConst (1 / 2) m * max P 0 * W) * t ^ β) := by
    calc ENNReal.ofReal (gE t ν ν)
        ≤ ∫⁻ x, ENNReal.ofReal (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂ν) ∂ν :=
          ofReal_integral_le_lintegral ν _ (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂ν ∂ν :=
          lintegral_mono fun x ↦ ofReal_integral_le_lintegral ν _ (fun _ ↦ (Real.exp_pos _).le)
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2) * ‖x - y‖ ^ 2 / t ^ 2)) ∂ν ∂ν := by
          congr 1; ext x; congr 1; ext y; congr 2; ring
      _ ≤ ∫⁻ _x, ENNReal.ofReal (shellConst (1 / 2) m * max P 0 * t ^ β) ∂ν :=
          lintegral_mono fun x ↦
            shell_lintegral_le ν (by norm_num : (0 : ℝ) < 1 / 2) ht hP0 htβ m x (hshell_ball x)
      _ = ENNReal.ofReal (shellConst (1 / 2) m * max P 0 * t ^ β) * ν univ := lintegral_const _
      _ ≤ ENNReal.ofReal (shellConst (1 / 2) m * max P 0 * t ^ β) * ENNReal.ofReal W :=
          mul_le_mul' le_rfl hν_univ
      _ = ENNReal.ofReal ((shellConst (1 / 2) m * max P 0 * W) * t ^ β) := by
          have hsc : 0 ≤ shellConst (1 / 2) m := shellConst_nonneg (by norm_num) m
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hsc : 0 ≤ shellConst (1 / 2) m := shellConst_nonneg (by norm_num) m
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn

/-! ### Measurability of `SE` and kernel pairings -/

private lemma continuous_charFun_PA (μ : Measure (Z k m)) [IsFiniteMeasure μ] :
    Continuous (fun p : Mat k m × E m ↦ charFun (μ.map (PA p.1)) p.2) := by
  have heq : (fun p : Mat k m × E m ↦ charFun (μ.map (PA p.1)) p.2) =
      fun p ↦ ∫ z : Z k m, Complex.exp (((inner ℝ (PA p.1 z) p.2 : ℝ) : ℂ) * Complex.I) ∂μ := by
    funext ⟨A, ξ⟩
    dsimp only
    have hcont : Continuous (fun y : E m ↦
        Complex.exp (((inner ℝ y ξ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.inner (continuous_const : Continuous (fun _ : E m ↦ ξ)))).mul
          (continuous_const : Continuous (fun _ : E m ↦ Complex.I)))
    rw [charFun_apply]
    trans ∫ y : E m, Complex.exp (((inner ℝ y ξ : ℝ) : ℂ) * Complex.I) ∂(μ.map (PA A))
    · congr 1
    · exact MeasureTheory.integral_map (continuous_PA_single A).measurable.aemeasurable
        hcont.aestronglyMeasurable
  rw [heq]
  refine MeasureTheory.continuous_of_dominated (bound := fun _ : Z k m ↦ (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · intro p
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_PA_single p.1).inner
          (continuous_const : Continuous (fun _ : Z k m ↦ p.2)))).mul
        (continuous_const : Continuous (fun _ : Z k m ↦ Complex.I)))).aestronglyMeasurable
  · intro p
    filter_upwards with z
    simp [Complex.norm_exp_ofReal_mul_I]
  · filter_upwards with z
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_PA_prod.comp
          (continuous_fst.prodMk
            (continuous_const : Continuous (fun _ : Mat k m × E m ↦ z)))).inner
          continuous_snd)).mul
        (continuous_const : Continuous (fun _ : Mat k m × E m ↦ Complex.I)))

private lemma measurable_SE_mat (M : ℕ) (t : ℝ) (μ : Measure (Z k m)) [IsFiniteMeasure μ] :
    Measurable (fun A : Mat k m ↦ SE M t (μ.map (PA A))) := by
  have hcont : Continuous (fun p : Mat k m × E m ↦
      ‖charFun (μ.map (PA p.1)) p.2‖ ^ 2 * (t ^ 2 * ‖p.2‖ ^ 2) ^ (2 * M) *
        Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖p.2‖ ^ 2) / 2)) := by
    have h1 : Continuous (fun p : Mat k m × E m ↦ ‖charFun (μ.map (PA p.1)) p.2‖ ^ 2) :=
      (continuous_charFun_PA μ).norm.pow 2
    have h2 : Continuous (fun p : Mat k m × E m ↦ (t ^ 2 * ‖p.2‖ ^ 2) ^ (2 * M)) :=
      (continuous_const.mul (continuous_snd.norm.pow 2)).pow (2 * M)
    have h3 : Continuous (fun p : Mat k m × E m ↦
        Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖p.2‖ ^ 2) / 2)) :=
      Real.continuous_exp.comp
        ((continuous_const.mul (continuous_const.mul (continuous_snd.norm.pow 2))).div_const 2)
    exact (h1.mul h2).mul h3
  exact hcont.stronglyMeasurable.integral_prod_right'.measurable

private noncomputable def gaussPA (s : ℝ) (A : Mat k m) (z w : Z k m) : ℝ :=
  Real.exp (-‖PA A z - PA A w‖ ^ 2 / (2 * s ^ 2))

private lemma continuous_gaussPA_mat (s : ℝ) (z w : Z k m) :
    Continuous (fun A : Mat k m ↦ gaussPA s A z w) := by
  dsimp only [gaussPA]
  have h1 : Continuous (fun A : Mat k m ↦ PA A z) :=
    (continuous_PA_prod (k := k) (m := m)).comp
      ((continuous_id : Continuous (id : Mat k m → Mat k m)).prodMk
        (continuous_const : Continuous (fun _ : Mat k m ↦ z)))
  have h2 : Continuous (fun A : Mat k m ↦ PA A w) :=
    (continuous_PA_prod (k := k) (m := m)).comp
      ((continuous_id : Continuous (id : Mat k m → Mat k m)).prodMk
        (continuous_const : Continuous (fun _ : Mat k m ↦ w)))
  exact Real.continuous_exp.comp
    ((((h1.sub h2).norm.pow 2).neg).div_const (2 * s ^ 2))

private lemma continuous_gaussPA_zw (s : ℝ) (A : Mat k m) :
    Continuous (fun p : Z k m × Z k m ↦ gaussPA s A p.1 p.2) := by
  dsimp only [gaussPA]
  have h1 : Continuous (fun p : Z k m × Z k m ↦ PA A p.1) :=
    (continuous_PA_single A).comp
      (continuous_fst : Continuous (Prod.fst : Z k m × Z k m → Z k m))
  have h2 : Continuous (fun p : Z k m × Z k m ↦ PA A p.2) :=
    (continuous_PA_single A).comp
      (continuous_snd : Continuous (Prod.snd : Z k m × Z k m → Z k m))
  exact Real.continuous_exp.comp
    ((((h1.sub h2).norm.pow 2).neg).div_const (2 * s ^ 2))

private lemma continuous_gaussPA_wz (s : ℝ) (A : Mat k m) :
    Continuous (fun p : Z k m × Z k m ↦ gaussPA s A p.2 p.1) := by
  dsimp only [gaussPA]
  have h1 : Continuous (fun p : Z k m × Z k m ↦ PA A p.2) :=
    (continuous_PA_single A).comp
      (continuous_snd : Continuous (Prod.snd : Z k m × Z k m → Z k m))
  have h2 : Continuous (fun p : Z k m × Z k m ↦ PA A p.1) :=
    (continuous_PA_single A).comp
      (continuous_fst : Continuous (Prod.fst : Z k m × Z k m → Z k m))
  exact Real.continuous_exp.comp
    ((((h1.sub h2).norm.pow 2).neg).div_const (2 * s ^ 2))

private lemma continuous_gaussPA_z (s : ℝ) (A : Mat k m) (w : Z k m) :
    Continuous (fun z : Z k m ↦ gaussPA s A z w) := by
  dsimp only [gaussPA]
  have h1 : Continuous (fun z : Z k m ↦ PA A z) := continuous_PA_single A
  have h2 : Continuous (fun _ : Z k m ↦ PA A w) := continuous_const
  exact Real.continuous_exp.comp
    ((((h1.sub h2).norm.pow 2).neg).div_const (2 * s ^ 2))

private lemma gaussPA_le_one (s : ℝ) (A : Mat k m) (z w : Z k m) :
    gaussPA s A z w ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private lemma ofReal_gE_PA_eq (s : ℝ) (A : Mat k m) (μ σ : Measure (Z k m))
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] :
    ENNReal.ofReal (gE s (μ.map (PA A)) (σ.map (PA A))) =
      ∫⁻ w, (∫⁻ z, ENNReal.ofReal (gaussPA s A z w) ∂μ) ∂σ := by
  have hPA : Measurable (PA A) := (continuous_PA_single A).measurable
  have hinner : ∀ x : E m,
      ∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * s ^ 2)) ∂(σ.map (PA A)) =
        ∫ w, Real.exp (-‖x - PA A w‖ ^ 2 / (2 * s ^ 2)) ∂σ := fun x ↦
    MeasureTheory.integral_map hPA.aemeasurable
      (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const
          (2 * s ^ 2))).aestronglyMeasurable
  have hcont_outer : Continuous (fun x : E m ↦
      ∫ w, Real.exp (-‖x - PA A w‖ ^ 2 / (2 * s ^ 2)) ∂σ) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ : Z k m ↦ (1 : ℝ)) ?_ ?_
      (integrable_const (1 : ℝ)) ?_
    · intro x
      exact (Real.continuous_exp.comp
        ((((continuous_const.sub (continuous_PA_single A)).norm.pow 2).neg).div_const
          (2 * s ^ 2))).aestronglyMeasurable
    · intro x
      filter_upwards with w
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    · filter_upwards with w
      exact Real.continuous_exp.comp
        ((((continuous_id.sub continuous_const).norm.pow 2).neg).div_const (2 * s ^ 2))
  have houter : gE s (μ.map (PA A)) (σ.map (PA A)) =
      ∫ z, (∫ w, gaussPA s A z w ∂σ) ∂μ := by
    unfold gE
    simp_rw [hinner]
    exact MeasureTheory.integral_map hPA.aemeasurable hcont_outer.aestronglyMeasurable
  rw [houter]
  have hint_inner : ∀ z : Z k m, Integrable (fun w ↦ gaussPA s A z w) σ := by
    intro z
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact (Real.continuous_exp.comp
        ((((continuous_const.sub (continuous_PA_single A)).norm.pow 2).neg).div_const
          (2 * s ^ 2))).aestronglyMeasurable
    · filter_upwards with w
      dsimp only [gaussPA]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact gaussPA_le_one s A z w
  have hint_outer : Integrable (fun z ↦ ∫ w, gaussPA s A z w ∂σ) μ := by
    refine Integrable.mono' (integrable_const (σ.real univ)) ?_ ?_
    · exact (hcont_outer.comp (continuous_PA_single A)).aestronglyMeasurable
    · filter_upwards with z
      have h0 : 0 ≤ ∫ w, gaussPA s A z w ∂σ :=
        integral_nonneg fun w ↦ (Real.exp_pos _).le
      rw [Real.norm_of_nonneg h0]
      calc ∫ w, gaussPA s A z w ∂σ
          ≤ ∫ _w, (1 : ℝ) ∂σ :=
            integral_mono (hint_inner z) (integrable_const 1) fun w ↦ gaussPA_le_one s A z w
        _ = σ.real univ := by simp
  rw [ofReal_integral_eq_lintegral_ofReal hint_outer
    (ae_of_all _ fun z ↦ integral_nonneg fun w ↦ (Real.exp_pos _).le)]
  have hinner_l : ∀ z, ENNReal.ofReal (∫ w, gaussPA s A z w ∂σ) =
      ∫⁻ w, ENNReal.ofReal (gaussPA s A z w) ∂σ := fun z ↦
    ofReal_integral_eq_lintegral_ofReal (hint_inner z)
      (ae_of_all _ fun w ↦ (Real.exp_pos _).le)
  simp_rw [hinner_l]
  have hmeas_zw : Measurable (fun p : Z k m × Z k m ↦ ENNReal.ofReal (gaussPA s A p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussPA_zw s A).measurable
  exact MeasureTheory.lintegral_lintegral_swap hmeas_zw.aemeasurable

private lemma measurable_ennreal_tsum' {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ ∑' i, f i x) := by
  have heq : (fun x ↦ ∑' i, f i x) = fun x ↦ ⨆ s : Finset ι, ∑ i ∈ s, f i x := by
    funext x; exact ENNReal.tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun i _ ↦ hf i

private noncomputable def matIdx (r : ℕ) (A : Mat k m) : Fin m → Fin k → ℤ :=
  fun i j ↦ ⌊(2 : ℝ) ^ r * A i j⌋

private noncomputable def idxToMat (r : ℕ) (q : Fin m → Fin k → ℤ) : Mat k m :=
  fun i j ↦ (q i j : ℝ) * (2 : ℝ)⁻¹ ^ r

private lemma tendsto_roundMat (A : Mat k m) :
    Tendsto (fun r : ℕ ↦ idxToMat r (matIdx r A)) atTop (𝓝 A) := by
  have hcoord : ∀ (i : Fin m) (j : Fin k),
      Tendsto (fun r : ℕ ↦ idxToMat r (matIdx r A) i j) atTop (𝓝 (A i j)) := by
    intro i j
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have ht : Tendsto (fun r : ℕ ↦ (2 : ℝ)⁻¹ ^ r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp ht ε hε
    refine ⟨R, fun r hr ↦ ?_⟩
    have h1 : |idxToMat r (matIdx r A) i j - A i j| ≤ (2 : ℝ)⁻¹ ^ r := by
      dsimp [idxToMat, matIdx]
      have hpow : (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r = 1 := by rw [← mul_pow]; norm_num
      have hfl1 : (⌊(2 : ℝ) ^ r * A i j⌋ : ℝ) ≤ (2 : ℝ) ^ r * A i j := Int.floor_le _
      have hfl2 : (2 : ℝ) ^ r * A i j < (⌊(2 : ℝ) ^ r * A i j⌋ : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hpos : 0 < (2 : ℝ)⁻¹ ^ r := by positivity
      have hmul1 : (⌊(2 : ℝ) ^ r * A i j⌋ : ℝ) * (2 : ℝ)⁻¹ ^ r ≤ A i j := by
        calc (⌊(2 : ℝ) ^ r * A i j⌋ : ℝ) * (2 : ℝ)⁻¹ ^ r
            ≤ ((2 : ℝ) ^ r * A i j) * (2 : ℝ)⁻¹ ^ r := mul_le_mul_of_nonneg_right hfl1 hpos.le
          _ = A i j * ((2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r) := by ring
          _ = A i j := by rw [hpow, mul_one]
      have hmul2 : A i j < (⌊(2 : ℝ) ^ r * A i j⌋ : ℝ) * (2 : ℝ)⁻¹ ^ r + (2 : ℝ)⁻¹ ^ r := by
        calc A i j
            = A i j * ((2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r) := by rw [hpow, mul_one]
          _ = ((2 : ℝ) ^ r * A i j) * (2 : ℝ)⁻¹ ^ r := by ring
          _ < ((⌊(2 : ℝ) ^ r * A i j⌋ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r :=
              mul_lt_mul_of_pos_right hfl2 hpos
          _ = (⌊(2 : ℝ) ^ r * A i j⌋ : ℝ) * (2 : ℝ)⁻¹ ^ r + (2 : ℝ)⁻¹ ^ r := by ring
      rw [abs_le]
      constructor <;> linarith
    have h2 := hR r hr
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
    rw [Real.dist_eq]
    exact h1.trans_lt h2
  let f : ℕ → Fin m → Fin k → ℝ := fun r i j ↦ idxToMat r (matIdx r A) i j
  let g : Fin m → Fin k → ℝ := fun i j ↦ A i j
  have hpi : Tendsto f atTop (𝓝 g) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hcoord i j
  exact hpi

private lemma measurable_gE_kernel {T : Type*} [MeasurableSpace T]
    (N : T → Mat k m) (hN : Measurable N)
    (τ : ProbabilityTheory.Kernel T (Z k m))
    (μ : Measure (Z k m)) [IsFiniteMeasure μ]
    (hτ : ∀ t, IsFiniteMeasure (τ t)) (s : ℝ) :
    Measurable (fun t : T ↦ gE s (μ.map (PA (N t))) ((τ t).map (PA (N t)))) := by
  let H : Mat k m → Z k m → ℝ≥0∞ :=
    fun A w ↦ ∫⁻ z, ENNReal.ofReal (gaussPA s A z w) ∂μ
  let F : ℕ → T → ℝ≥0∞ :=
    fun r t ↦ ∫⁻ w, H (idxToMat r (matIdx r (N t))) w ∂(τ t)
  have hF_meas : ∀ r : ℕ, Measurable (F r) := by
    intro r
    have hEq : F r = fun t ↦ ∑' q : Fin m → Fin k → ℤ,
        ({t' : T | matIdx r (N t') = q}).indicator
          (fun t' ↦ ∫⁻ w, H (idxToMat r q) w ∂(τ t')) t := by
      funext t
      symm
      rw [tsum_eq_single (matIdx r (N t))]
      · simp [F]
      · intro q hq
        simp [Set.indicator, Ne.symm hq]
    rw [hEq]
    refine measurable_ennreal_tsum' fun q ↦ ?_
    have hset : MeasurableSet {t' : T | matIdx r (N t') = q} := by
      have hEqSet : {t' : T | matIdx r (N t') = q} =
          ⋂ i : Fin m, ⋂ j : Fin k,
            (fun t' : T ↦ (2 : ℝ) ^ r * N t' i j) ⁻¹' Set.Ico (q i j : ℝ) ((q i j : ℝ) + 1) := by
        ext t'
        simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ico,
          funext_iff, matIdx, Int.floor_eq_iff]
      rw [hEqSet]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      have hcoord : Measurable (fun t' : T ↦ N t' i j) :=
        (continuous_mat_entry i j).measurable.comp hN
      exact (measurable_const.mul hcoord) measurableSet_Ico
    have hHq : Measurable (H (idxToMat r q)) := by
      have hjoint : Measurable (fun p : Z k m × Z k m ↦
          ENNReal.ofReal (gaussPA s (idxToMat r q) p.2 p.1)) :=
        ENNReal.measurable_ofReal.comp (continuous_gaussPA_wz s (idxToMat r q)).measurable
      exact hjoint.lintegral_prod_right'
    exact ((Measure.measurable_lintegral hHq).comp τ.measurable).indicator hset
  have hF_tendsto : ∀ t : T,
      Tendsto (fun r ↦ F r t) atTop (𝓝 (∫⁻ w, H (N t) w ∂(τ t))) := by
    intro t
    haveI : IsFiniteMeasure (τ t) := hτ t
    have hH_tendsto : ∀ w : Z k m,
        Tendsto (fun r ↦ H (idxToMat r (matIdx r (N t))) w) atTop (𝓝 (H (N t) w)) := by
      intro w
      refine MeasureTheory.tendsto_lintegral_of_dominated_convergence
        (fun _ : Z k m ↦ (1 : ℝ≥0∞)) ?_ ?_ ?_ ?_
      · intro r
        exact ENNReal.measurable_ofReal.comp
          (continuous_gaussPA_z s (idxToMat r (matIdx r (N t))) w).measurable
      · intro r
        filter_upwards with z
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (gaussPA_le_one s _ z w)
      · rw [lintegral_const, one_mul]
        exact measure_ne_top μ univ
      · filter_upwards with z
        have hcont : Continuous (fun A : Mat k m ↦ ENNReal.ofReal (gaussPA s A z w)) :=
          ENNReal.continuous_ofReal.comp (continuous_gaussPA_mat s z w)
        exact (hcont.tendsto (N t)).comp (tendsto_roundMat (N t))
    refine MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (fun _ : Z k m ↦ μ univ) ?_ ?_ ?_ ?_
    · intro r
      have hjoint : Measurable (fun p : Z k m × Z k m ↦
          ENNReal.ofReal (gaussPA s (idxToMat r (matIdx r (N t))) p.2 p.1)) :=
        ENNReal.measurable_ofReal.comp
          (continuous_gaussPA_wz s (idxToMat r (matIdx r (N t)))).measurable
      exact hjoint.lintegral_prod_right'
    · intro r
      filter_upwards with w
      calc H (idxToMat r (matIdx r (N t))) w
          ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun z ↦ by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (gaussPA_le_one s _ z w)
        _ = μ univ := by simp
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (measure_ne_top μ univ) (measure_ne_top (τ t) univ)
    · filter_upwards with w
      exact hH_tendsto w
  have hL_meas : Measurable (fun t : T ↦ ∫⁻ w, H (N t) w ∂(τ t)) :=
    measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr hF_tendsto)
  have hEq_real : (fun t : T ↦ gE s (μ.map (PA (N t))) ((τ t).map (PA (N t)))) =
      fun t ↦ (∫⁻ w, H (N t) w ∂(τ t)).toReal := by
    funext t
    haveI : IsFiniteMeasure (τ t) := hτ t
    dsimp only [H]
    rw [← ofReal_gE_PA_eq s (N t) μ (τ t),
      ENNReal.toReal_ofReal (show 0 ≤ gE s _ _ from
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  rw [hEq_real]
  exact ENNReal.measurable_toReal.comp hL_meas

private lemma measurable_dop {T : Type*} [MeasurableSpace T] (j : ℕ)
    (a : T → ℕ → ℝ) (ha : ∀ l, Measurable (fun t ↦ a t l)) :
    ∀ i : ℕ, Measurable (fun t ↦ dop j (a t) i) := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    intro i
    change Measurable (fun t ↦ dop j (a t) (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j (a t) i)
    exact (ih (i + 1)).sub (measurable_const.mul (ih i))

/-! ### Elementary bounds and integral Cauchy--Schwarz -/

private lemma inv_two_pow_rpow_neg_nat (n m : ℕ) :
    ((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ)) = (2 : ℝ) ^ (n * m) := by
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) n, ← Real.rpow_mul (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  have h : -((n : ℝ) * -(m : ℝ)) = ((n * m : ℕ) : ℝ) := by push_cast; ring
  rw [h, Real.rpow_natCast]

private lemma SE_nonneg (M : ℕ) (t : ℝ) (α : Measure (E m)) : 0 ≤ SE M t α :=
  integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) _)) (Real.exp_pos _).le

private lemma gE_nonneg (t : ℝ) (α β : Measure (E m)) : 0 ≤ gE t α β :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma J_nonneg {t : ℝ} (ht : 0 < t) (α β : Measure (E m)) : 0 ≤ J t α β :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (gE_nonneg t α β)

private lemma gE_le_mul_univ (t : ℝ) (α β : Measure (E m)) {W : ℝ} (hW : 0 ≤ W)
    (hα : α univ ≤ ENNReal.ofReal W) (hβ : β univ ≤ ENNReal.ofReal W) :
    gE t α β ≤ W ^ 2 := by
  have h1 : ENNReal.ofReal (gE t α β) ≤ ENNReal.ofReal (W ^ 2) := by
    calc ENNReal.ofReal (gE t α β)
        ≤ ∫⁻ x, ENNReal.ofReal (∫ y, Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2)) ∂β) ∂α :=
          ofReal_integral_le_lintegral α _ (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * t ^ 2))) ∂β ∂α :=
          lintegral_mono fun x ↦ ofReal_integral_le_lintegral β _ (fun _ ↦ (Real.exp_pos _).le)
      _ ≤ ∫⁻ _x, ∫⁻ _y, (1 : ℝ≥0∞) ∂β ∂α :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      _ = β univ * α univ := by simp [lintegral_const]
      _ ≤ ENNReal.ofReal W * ENNReal.ofReal W := mul_le_mul' hβ hα
      _ = ENNReal.ofReal (W ^ 2) := by rw [← ENNReal.ofReal_mul hW, sq]
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg W)).mp h1

private lemma lintegral_sqrt_le {T : Type*} [MeasurableSpace T] (lam : Measure T)
    {f : T → ℝ} (hf_meas : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    {X W : ℝ} (hX : 0 ≤ X) (hW : 0 < W)
    (hlam : lam univ ≤ ENNReal.ofReal W)
    (hint : ∫⁻ t, ENNReal.ofReal (f t) ∂lam ≤ ENNReal.ofReal X) :
    ∫⁻ t, ENNReal.ofReal (√(f t)) ∂lam ≤ ENNReal.ofReal (√(X * W)) := by
  have hf_m : Measurable (fun t ↦ ENNReal.ofReal (f t)) := ENNReal.measurable_ofReal.comp hf_meas
  rcases eq_or_lt_of_le hX with rfl | hXpos
  · have hzero : ∫⁻ t, ENNReal.ofReal (f t) ∂lam = 0 :=
      le_antisymm (by simpa using hint) zero_le
    have hae : ∀ᵐ t ∂lam, ENNReal.ofReal (f t) = 0 :=
      (lintegral_eq_zero_iff hf_m).mp hzero
    have hsqrt_zero : ∫⁻ t, ENNReal.ofReal (√(f t)) ∂lam = 0 := by
      have hm : Measurable (fun t ↦ ENNReal.ofReal (√(f t))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hf_meas)
      rw [lintegral_eq_zero_iff hm]
      filter_upwards [hae] with t ht
      have hfeq : f t = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp ht) (hf0 t)
      simp [hfeq]
    rw [hsqrt_zero]
    exact zero_le
  · let A : ℝ := √(X / W)
    have hA : 0 < A := Real.sqrt_pos.mpr (div_pos hXpos hW)
    have hpt : ∀ t, ENNReal.ofReal (√(f t)) ≤
        ENNReal.ofReal (1 / (2 * A)) * ENNReal.ofReal (f t) + ENNReal.ofReal (A / 2) := by
      intro t
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hf0 t)) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsq : 0 ≤ (√(f t) - A) ^ 2 := sq_nonneg _
      have hfsq : √(f t) ^ 2 = f t := Real.sq_sqrt (hf0 t)
      have hmul : 2 * A * √(f t) ≤ f t + A ^ 2 := by nlinarith
      have hdiv : √(f t) ≤ (f t + A ^ 2) / (2 * A) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have heq : (f t + A ^ 2) / (2 * A) = 1 / (2 * A) * f t + A / 2 := by
        field_simp [hA.ne']
      linarith
    calc ∫⁻ t, ENNReal.ofReal (√(f t)) ∂lam
        ≤ ∫⁻ t, (ENNReal.ofReal (1 / (2 * A)) * ENNReal.ofReal (f t) +
            ENNReal.ofReal (A / 2)) ∂lam :=
          lintegral_mono hpt
      _ = (∫⁻ t, ENNReal.ofReal (1 / (2 * A)) * ENNReal.ofReal (f t) ∂lam) +
            ∫⁻ _t, ENNReal.ofReal (A / 2) ∂lam :=
          lintegral_add_left (measurable_const.mul hf_m) _
      _ = ENNReal.ofReal (1 / (2 * A)) * (∫⁻ t, ENNReal.ofReal (f t) ∂lam) +
            ENNReal.ofReal (A / 2) * lam univ := by
          rw [lintegral_const_mul _ hf_m, lintegral_const]
      _ ≤ ENNReal.ofReal (1 / (2 * A)) * ENNReal.ofReal X +
            ENNReal.ofReal (A / 2) * ENNReal.ofReal W :=
          add_le_add (mul_le_mul' le_rfl hint) (mul_le_mul' le_rfl hlam)
      _ = ENNReal.ofReal (1 / (2 * A) * X + A / 2 * W) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (√(X * W)) := by
          congr 1
          have hAsq : A ^ 2 = X / W := Real.sq_sqrt (div_nonneg hXpos.le hW.le)
          have hAW : A * W = √(X * W) := by
            have h1 : (A * W) ^ 2 = X * W := by
              calc (A * W) ^ 2 = A ^ 2 * W ^ 2 := by ring
                _ = (X / W) * W ^ 2 := by rw [hAsq]
                _ = X * W := by field_simp [hW.ne']
            rw [← h1, Real.sqrt_sq (by positivity)]
          have h2 : 1 / (2 * A) * X = √(X * W) / 2 := by
            rw [← hAW]
            have h3 : X = A ^ 2 * W := by rw [hAsq]; field_simp [hW.ne']
            rw [h3]; field_simp [hA.ne']
          linarith

private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq, lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ### Main theorem -/

/-- The average pairing of one source with a family of tests is bounded by the ball masses `S` of the
source and `O` of the projected tests at all dyadic scales. -/
theorem pairing_avg (hk : 1 ≤ k) (hm : 1 ≤ m) (b W : ℝ) (hb : 0 < b) (hW : 0 < W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Type) [MeasurableSpace T] (lam : Measure T) (N : T → Mat k m)
      (τ : ProbabilityTheory.Kernel T (Z k m)) (μ : Measure (Z k m)) (K : Set (Z k m))
      (S O : ℕ → ℝ), lam univ ≤ ENNReal.ofReal W → Measurable N →
      (∀ f : Mat k m → ℝ≥0∞, Measurable f → ∫⁻ t, f (N t) ∂lam ≤ 8 * ∫⁻ A in box k m b, f A) →
      IsCompact K → μ Kᶜ = 0 → μ univ ≤ ENNReal.ofReal W → (∀ t, τ t univ ≤ ENNReal.ofReal W) →
      (∀ t, ∃ G, IsCompact G ∧ G ⊆ sing (N t) K ∧ τ t Gᶜ = 0) →
      (∀ n, 0 ≤ S n ∧ ∀ x, μ (Metric.closedBall x ((2 : ℝ)⁻¹ ^ n)) ≤ ENNReal.ofReal (S n)) →
      (∀ n, 0 ≤ O n ∧ ∀ t p, ((τ t).map (PA (N t))) (Metric.closedBall p ((2 : ℝ)⁻¹ ^ n)) ≤
        ENNReal.ofReal (O n)) →
      (∃ d β P : ℝ, (m : ℝ) < d ∧ d ≤ k + m ∧ 0 ≤ β ∧ β ≤ m ∧ 2 * (m : ℝ) < d + β ∧ Frost μ d P ∧
        ∀ t, Frost ((τ t).map (PA (N t))) β P) →
      Summable (fun n : ℕ ↦ (2 : ℝ) ^ (n * m) * √(S n * O n)) →
      ∀ i : ℕ, ∫⁻ t, ENNReal.ofReal (J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA (N t))) ((τ t).map (PA (N t)))) ∂lam ≤
        ENNReal.ofReal (C * (∑' n : ℕ, (2 : ℝ) ^ ((i + n) * m) * √(S (i + n) * O (i + n)) +
          ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * ((2 : ℝ) ^ (n * m) * √(S n * O n)) +
          (4 : ℝ)⁻¹ ^ i)) := by
  let M : ℕ := k + m
  have hM1 : 1 ≤ M := by omega
  have hM4 : k ≤ 4 * M := by omega
  obtain ⟨C_SE, c₀, hC_SE, hc₀, hSE_le⟩ := lintegral_SE_le hk hm M hM4 b hb
  obtain ⟨C_D, hC_D, hdop_le⟩ := dop_J_le m M
  obtain ⟨C_seq, hC_seq, hseq_solve⟩ := seq_solve M hM1
  let C_gZ : ℝ := shellConst c₀ (k + m) *
    (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ k * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m) * W
  have hC_gZ : 0 ≤ C_gZ := by
    have := shellConst_nonneg hc₀ (k + m)
    positivity
  let C_gE : ℝ := shellConst (1 / 2) m * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ m * W
  have hC_gE : 0 ≤ C_gE := by
    have := shellConst_nonneg (by norm_num : (0 : ℝ) < 1 / 2) m
    positivity
  let C_dop : ℝ := C_D * √(C_gE * (8 * C_SE * C_gZ) * W)
  have hC_dop : 0 ≤ C_dop := by positivity
  let C_init : ℝ := (M : ℝ) * (2 : ℝ) ^ (M * m) * W ^ 3
  have hC_init : 0 ≤ C_init := by positivity
  let C_in : ℝ := max C_dop C_init
  have hC_in : 0 ≤ C_in := le_trans hC_dop (le_max_left _ _)
  refine ⟨C_seq * C_in, mul_nonneg hC_seq hC_in, ?_⟩
  intro T _ lam N τ μ K S O hlam_univ hN hlam_box hK hμK hμ_univ hτ_univ hG_ex
    hS hO hFrost hsum i
  haveI : IsFiniteMeasure μ := ⟨hμ_univ.trans_lt ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure lam := ⟨hlam_univ.trans_lt ENNReal.ofReal_lt_top⟩
  have hτ_fin : ∀ t, IsFiniteMeasure (τ t) :=
    fun t ↦ ⟨(hτ_univ t).trans_lt ENNReal.ofReal_lt_top⟩
  have hμ_map_univ : ∀ A : Mat k m, (μ.map (PA A)) univ ≤ ENNReal.ofReal W := fun A ↦ by
    rw [Measure.map_apply (continuous_PA_single A).measurable MeasurableSet.univ, preimage_univ]
    exact hμ_univ
  have hτ_map_univ : ∀ t, ((τ t).map (PA (N t))) univ ≤ ENNReal.ofReal W := fun t ↦ by
    rw [Measure.map_apply (continuous_PA_single (N t)).measurable MeasurableSet.univ, preimage_univ]
    exact hτ_univ t
  let Jseq : T → ℕ → ℝ := fun t l ↦
    J ((2 : ℝ)⁻¹ ^ l) (μ.map (PA (N t))) ((τ t).map (PA (N t)))
  let Dseq : T → ℕ → ℝ := fun t n ↦ dop M (Jseq t) n
  let a : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n * m) * √(S n * O n)
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ by positivity
  -- Measurability of Jseq and Dseq
  have hJ_meas : ∀ l : ℕ, Measurable (fun t ↦ Jseq t l) := fun l ↦
    measurable_const.mul (measurable_gE_kernel N hN τ μ hτ_fin ((2 : ℝ)⁻¹ ^ l))
  have hD_meas : ∀ n : ℕ, Measurable (fun t ↦ ENNReal.ofReal |Dseq t n|) := fun n ↦
    ENNReal.measurable_ofReal.comp ((measurable_dop M Jseq hJ_meas n).abs)
  -- Step 4: L¹ bound on D_n
  have hD_int : ∀ n : ℕ,
      ∫⁻ t, ENNReal.ofReal |Dseq t n| ∂lam ≤ ENNReal.ofReal (C_dop * a n) := by
    intro n
    have htn : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
    have hSn : 0 ≤ S n := (hS n).1
    have hOn : 0 ≤ O n := (hO n).1
    -- Step 2a: gZ bound
    have hgZ : gZ c₀ ((2 : ℝ)⁻¹ ^ n) μ ≤ C_gZ * S n :=
      gZ_le_of_ball hc₀ htn hW.le hSn μ hμ_univ (hS n).2
    -- Step 2b: pointwise gE bound
    have hgE : ∀ t, gE ((2 : ℝ)⁻¹ ^ n) ((τ t).map (PA (N t))) ((τ t).map (PA (N t))) ≤
        C_gE * O n := fun t ↦
      gE_le_of_ball htn hW.le hOn _ (hτ_map_univ t) ((hO n).2 t)
    -- Step 3: lintegral bound on SE
    have hSE_int : ∫⁻ t, ENNReal.ofReal (SE M ((2 : ℝ)⁻¹ ^ n) (μ.map (PA (N t)))) ∂lam ≤
        ENNReal.ofReal ((8 * C_SE * C_gZ) * (2 : ℝ) ^ (n * m) * S n) := by
      have h1 := hlam_box (fun A ↦ ENNReal.ofReal (SE M ((2 : ℝ)⁻¹ ^ n) (μ.map (PA A))))
        (ENNReal.measurable_ofReal.comp (measurable_SE_mat M ((2 : ℝ)⁻¹ ^ n) μ))
      have h2 := hSE_le μ ((2 : ℝ)⁻¹ ^ n) htn
      calc ∫⁻ t, ENNReal.ofReal (SE M ((2 : ℝ)⁻¹ ^ n) (μ.map (PA (N t)))) ∂lam
          ≤ 8 * ∫⁻ A in box k m b, ENNReal.ofReal (SE M ((2 : ℝ)⁻¹ ^ n) (μ.map (PA A))) := h1
        _ ≤ 8 * ENNReal.ofReal (C_SE * ((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ)) * gZ c₀ ((2 : ℝ)⁻¹ ^ n) μ) :=
            mul_le_mul' le_rfl h2
        _ = ENNReal.ofReal (8 * (C_SE * (2 : ℝ) ^ (n * m) * gZ c₀ ((2 : ℝ)⁻¹ ^ n) μ)) := by
            rw [inv_two_pow_rpow_neg_nat, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]
        _ ≤ ENNReal.ofReal ((8 * C_SE * C_gZ) * (2 : ℝ) ^ (n * m) * S n) := by
            apply ENNReal.ofReal_le_ofReal
            have hfac : 0 ≤ 8 * (C_SE * (2 : ℝ) ^ (n * m)) := by positivity
            calc 8 * (C_SE * (2 : ℝ) ^ (n * m) * gZ c₀ ((2 : ℝ)⁻¹ ^ n) μ)
                = (8 * (C_SE * (2 : ℝ) ^ (n * m))) * gZ c₀ ((2 : ℝ)⁻¹ ^ n) μ := by ring
              _ ≤ (8 * (C_SE * (2 : ℝ) ^ (n * m))) * (C_gZ * S n) :=
                  mul_le_mul_of_nonneg_left hgZ hfac
              _ = (8 * C_SE * C_gZ) * (2 : ℝ) ^ (n * m) * S n := by ring
    -- Combine dop_J_le + pointwise gE bound + AM-GM on √SE
    let K_n : ℝ := C_D * √((2 : ℝ) ^ (n * m) * (C_gE * O n))
    have hK_n : 0 ≤ K_n := by positivity
    have hpt : ∀ t, ENNReal.ofReal |Dseq t n| ≤
        ENNReal.ofReal K_n * ENNReal.ofReal (√(SE M ((2 : ℝ)⁻¹ ^ n) (μ.map (PA (N t))))) := by
      intro t
      haveI : IsFiniteMeasure (μ.map (PA (N t))) :=
        ⟨(hμ_map_univ (N t)).trans_lt ENNReal.ofReal_lt_top⟩
      haveI : IsFiniteMeasure ((τ t).map (PA (N t))) :=
        ⟨(hτ_map_univ t).trans_lt ENNReal.ofReal_lt_top⟩
      rw [← ENNReal.ofReal_mul hK_n]
      apply ENNReal.ofReal_le_ofReal
      have hd := hdop_le (μ.map (PA (N t))) ((τ t).map (PA (N t))) n
      have hsqrt_gE :
          √(((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ)) *
              gE ((2 : ℝ)⁻¹ ^ n) ((τ t).map (PA (N t))) ((τ t).map (PA (N t)))) ≤
            √((2 : ℝ) ^ (n * m) * (C_gE * O n)) := by
        rw [inv_two_pow_rpow_neg_nat]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hgE t) (by positivity))
      calc |Dseq t n|
          ≤ C_D * √(SE M ((2 : ℝ)⁻¹ ^ n) (μ.map (PA (N t)))) *
              √(((2 : ℝ)⁻¹ ^ n) ^ (-(m : ℝ)) *
                gE ((2 : ℝ)⁻¹ ^ n) ((τ t).map (PA (N t))) ((τ t).map (PA (N t)))) := hd
        _ ≤ C_D * √(SE M ((2 : ℝ)⁻¹ ^ n) (μ.map (PA (N t)))) *
              √((2 : ℝ) ^ (n * m) * (C_gE * O n)) :=
            mul_le_mul_of_nonneg_left hsqrt_gE (by positivity)
        _ = K_n * √(SE M ((2 : ℝ)⁻¹ ^ n) (μ.map (PA (N t)))) := by dsimp [K_n]; ring
    have hSE_meas : Measurable (fun t ↦ SE M ((2 : ℝ)⁻¹ ^ n) (μ.map (PA (N t)))) :=
      (measurable_SE_mat M ((2 : ℝ)⁻¹ ^ n) μ).comp hN
    have hsqrt_int := lintegral_sqrt_le lam hSE_meas (fun t ↦ SE_nonneg M _ _)
      (by positivity : 0 ≤ (8 * C_SE * C_gZ) * (2 : ℝ) ^ (n * m) * S n) hW hlam_univ hSE_int
    calc ∫⁻ t, ENNReal.ofReal |Dseq t n| ∂lam
        ≤ ∫⁻ t, ENNReal.ofReal K_n *
            ENNReal.ofReal (√(SE M ((2 : ℝ)⁻¹ ^ n) (μ.map (PA (N t))))) ∂lam :=
          lintegral_mono hpt
      _ = ENNReal.ofReal K_n *
            ∫⁻ t, ENNReal.ofReal (√(SE M ((2 : ℝ)⁻¹ ^ n) (μ.map (PA (N t))))) ∂lam :=
          lintegral_const_mul _
            (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hSE_meas))
      _ ≤ ENNReal.ofReal K_n *
            ENNReal.ofReal (√(((8 * C_SE * C_gZ) * (2 : ℝ) ^ (n * m) * S n) * W)) :=
          mul_le_mul' le_rfl hsqrt_int
      _ = ENNReal.ofReal (K_n * √(((8 * C_SE * C_gZ) * (2 : ℝ) ^ (n * m) * S n) * W)) :=
          (ENNReal.ofReal_mul hK_n).symm
      _ = ENNReal.ofReal (C_dop * a n) := by
          congr 1
          dsimp [K_n, C_dop, a]
          have hsq : √((2 : ℝ) ^ (n * m) * (C_gE * O n)) *
              √(((8 * C_SE * C_gZ) * (2 : ℝ) ^ (n * m) * S n) * W) =
              √(C_gE * (8 * C_SE * C_gZ) * W) * ((2 : ℝ) ^ (n * m) * √(S n * O n)) := by
            rw [← Real.sqrt_mul (by positivity)]
            have h1 : (2 : ℝ) ^ (n * m) * (C_gE * O n) *
                ((8 * C_SE * C_gZ) * (2 : ℝ) ^ (n * m) * S n * W) =
                (C_gE * (8 * C_SE * C_gZ) * W) * (((2 : ℝ) ^ (n * m)) ^ 2 * (S n * O n)) := by
              ring
            rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (by positivity)]
          rw [mul_assoc, hsq]
          ring
  -- Step 5: lam-a.e. J_n(t) → 0
  obtain ⟨d, β, P, hd, hdn, hβ0, hβm, hdβ, hμ_frost, hτ_frost⟩ := hFrost
  have hae_good : ∀ᵐ t ∂lam, GoodSource M μ d (N t) := by
    let B : Set (Mat k m) :=
      toMeasurable (volume : Measure (Mat k m)) {A : Mat k m | ¬ GoodSource M μ d A}
    have hB_meas : MeasurableSet B := measurableSet_toMeasurable _ _
    have hB_vol : volume B = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp (ae_goodSource hk hm hd hμ_frost M hM4)
    have hlam_B : lam (N ⁻¹' B) = 0 := by
      have h1 : lam (N ⁻¹' B) = ∫⁻ t, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (N t) ∂lam := by
        have hcomp : (fun t ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (N t)) =
            (N ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          funext t; by_cases ht : N t ∈ B <;> simp [ht]
        rw [hcomp, lintegral_indicator_const (hN hB_meas), one_mul]
      rw [h1]
      have h2 := hlam_box (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hB_meas)
      have h3 : ∫⁻ A in box k m b, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) A = 0 := by
        refine le_antisymm ?_ zero_le
        calc ∫⁻ A in box k m b, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) A
            ≤ ∫⁻ A, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) A := setLIntegral_le_lintegral _ _
          _ = 1 * volume B := lintegral_indicator_const hB_meas 1
          _ = 0 := by rw [one_mul, hB_vol]
      exact le_antisymm (h2.trans (by rw [h3, mul_zero])) zero_le
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hlam_B
    exact subset_toMeasurable (volume : Measure (Mat k m)) {A : Mat k m | ¬ GoodSource M μ d A} ht
  have hae_tendsto : ∀ᵐ t ∂lam, Tendsto (Jseq t) atTop (𝓝 0) := by
    filter_upwards [hae_good] with t hgood
    haveI : IsFiniteMeasure (τ t) := hτ_fin t
    obtain ⟨G, hG_comp, hG_sub, hτG⟩ := hG_ex t
    have hβ_gE : ∀ s : ℝ, 0 < s → s ≤ 1 →
        gE s ((τ t).map (PA (N t))) ((τ t).map (PA (N t))) ≤
          (shellConst (1 / 2) m * max P 0 * W) * s ^ β :=
      fun s hs _ ↦ gE_le_of_frost ((τ t).map (PA (N t))) (hτ_map_univ t) hW.le hβ0 hβm
        (hτ_frost t) hs
    let ε : ℝ := (d + β - 2 * (m : ℝ)) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨C_t, hC_t⟩ := pairing_bound hk hm hK hμK hd hdn hμ_frost (le_refl M) hgood
      hG_comp hG_sub hτG hβ0 hβm hβ_gE hε
    refine squeeze_zero (fun n ↦ J_nonneg (by positivity) _ _) (fun n ↦ hC_t n) ?_
    have hexp_eq : (d + β - 2 * (m : ℝ)) / 2 - ε = ε := by dsimp [ε]; ring
    simp_rw [hexp_eq]
    have hpow_eq : (fun n : ℕ ↦ C_t * (2 : ℝ) ^ (-(n : ℝ) * ε)) =
        fun n : ℕ ↦ C_t * ((2 : ℝ) ^ (-ε)) ^ n := by
      funext n
      congr 1
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) n, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hpow_eq]
    have hlt1 : (2 : ℝ) ^ (-ε) < 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -ε < 0)
      simpa using this
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).const_mul C_t
  -- Step 6: lam-a.e. Summable (|D_n(t)|)
  have hae_summ : ∀ᵐ t ∂lam, Summable (fun n ↦ |Dseq t n|) := by
    have htsum_int : ∫⁻ t, ∑' n : ℕ, ENNReal.ofReal |Dseq t n| ∂lam ≠ ∞ := by
      have hlt : ∫⁻ t, ∑' n : ℕ, ENNReal.ofReal |Dseq t n| ∂lam < ∞ := by
        calc ∫⁻ t, ∑' n : ℕ, ENNReal.ofReal |Dseq t n| ∂lam
            = ∑' n : ℕ, ∫⁻ t, ENNReal.ofReal |Dseq t n| ∂lam :=
              lintegral_tsum fun n ↦ (hD_meas n).aemeasurable
          _ ≤ ∑' n : ℕ, ENNReal.ofReal (C_dop * a n) := ENNReal.tsum_le_tsum hD_int
          _ = ENNReal.ofReal (∑' n : ℕ, C_dop * a n) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hC_dop (ha0 n))
                (hsum.mul_left C_dop)).symm
          _ < ∞ := ENNReal.ofReal_lt_top
      exact hlt.ne
    have hae_lt : ∀ᵐ t ∂lam, ∑' n : ℕ, ENNReal.ofReal |Dseq t n| < ∞ :=
      ae_lt_top (measurable_ennreal_tsum' hD_meas) htsum_int
    filter_upwards [hae_lt] with t ht
    have hc : ∀ N' : ℕ, ∑ n ∈ Finset.range N', |Dseq t n| ≤
        (∑' n : ℕ, ENNReal.ofReal |Dseq t n|).toReal := by
      intro N'
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht.ne,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      exact ENNReal.sum_le_tsum (Finset.range N')
    exact summable_of_sum_range_le (fun n ↦ abs_nonneg _) hc
  -- Step 7: Apply seq_solve a.e. and integrate
  have hJ_small : ∀ t : T, ∑ n ∈ Finset.range M, |Jseq t n| ≤ (M : ℝ) * (2 : ℝ) ^ (M * m) * W ^ 2 := by
    intro t
    calc ∑ n ∈ Finset.range M, |Jseq t n|
        ≤ ∑ _n ∈ Finset.range M, (2 : ℝ) ^ (M * m) * W ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          have hnM : n ≤ M := le_of_lt (Finset.mem_range.mp hn)
          dsimp only [Jseq]
          rw [abs_of_nonneg (J_nonneg (by positivity) _ _)]
          dsimp only [J]
          rw [inv_two_pow_rpow_neg_nat]
          have hpow : (2 : ℝ) ^ (n * m) ≤ (2 : ℝ) ^ (M * m) :=
            pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right m hnM)
          have hgE_bd : gE ((2 : ℝ)⁻¹ ^ n) (μ.map (PA (N t))) ((τ t).map (PA (N t))) ≤ W ^ 2 :=
            gE_le_mul_univ _ _ _ hW.le (hμ_map_univ (N t)) (hτ_map_univ t)
          exact mul_le_mul hpow hgE_bd (gE_nonneg _ _ _) (by positivity)
      _ = (M : ℝ) * (2 : ℝ) ^ (M * m) * W ^ 2 := by
          simp [mul_assoc]
  let T₁ : T → ℝ≥0∞ := fun t ↦ ∑' n : ℕ, ENNReal.ofReal |Dseq t (i + n)|
  let T₂ : T → ℝ≥0∞ := fun t ↦
    ∑ n ∈ Finset.range i, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (i - n)) * ENNReal.ofReal |Dseq t n|
  let T₃ : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ)⁻¹ ^ i * ((M : ℝ) * (2 : ℝ) ^ (M * m) * W ^ 2))
  have hae_bd : ∀ᵐ t ∂lam, ENNReal.ofReal (Jseq t i) ≤
      ENNReal.ofReal C_seq * (T₁ t + T₂ t + T₃) := by
    filter_upwards [hae_tendsto, hae_summ] with t htend hsm
    have hsm_i : Summable (fun n ↦ |Dseq t (i + n)|) := by
      simpa [add_comm] using (summable_nat_add_iff i).mpr hsm
    have hss := hseq_solve (Jseq t) htend hsm i
    have hle_real : Jseq t i ≤ C_seq * (∑' n, |Dseq t (i + n)| +
        ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |Dseq t n| +
        (4 : ℝ)⁻¹ ^ i * ((M : ℝ) * (2 : ℝ) ^ (M * m) * W ^ 2)) := by
      calc Jseq t i
          ≤ |Jseq t i| := le_abs_self _
        _ ≤ C_seq * (∑' n, |Dseq t (i + n)| +
              ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |Dseq t n| +
              (4 : ℝ)⁻¹ ^ i * ∑ n ∈ Finset.range M, |Jseq t n|) := hss
        _ ≤ C_seq * (∑' n, |Dseq t (i + n)| +
              ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |Dseq t n| +
              (4 : ℝ)⁻¹ ^ i * ((M : ℝ) * (2 : ℝ) ^ (M * m) * W ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ hC_seq
            have := mul_le_mul_of_nonneg_left (hJ_small t) (by positivity : 0 ≤ (4 : ℝ)⁻¹ ^ i)
            linarith
    calc ENNReal.ofReal (Jseq t i)
        ≤ ENNReal.ofReal (C_seq * (∑' n, |Dseq t (i + n)| +
            ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |Dseq t n| +
            (4 : ℝ)⁻¹ ^ i * ((M : ℝ) * (2 : ℝ) ^ (M * m) * W ^ 2))) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal C_seq * (T₁ t + T₂ t + T₃) := by
          have h10 : 0 ≤ ∑' n, |Dseq t (i + n)| := tsum_nonneg fun _ ↦ abs_nonneg _
          have h20 : 0 ≤ ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * |Dseq t n| :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have h30 : 0 ≤ (4 : ℝ)⁻¹ ^ i * ((M : ℝ) * (2 : ℝ) ^ (M * m) * W ^ 2) := by positivity
          rw [ENNReal.ofReal_mul hC_seq, ENNReal.ofReal_add (add_nonneg h10 h20) h30,
            ENNReal.ofReal_add h10 h20,
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsm_i,
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
          dsimp only [T₁, T₂, T₃]
          have hsum_eq : ∑ n ∈ Finset.range i, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (i - n) * |Dseq t n|) =
              ∑ n ∈ Finset.range i, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (i - n)) * ENNReal.ofReal |Dseq t n| :=
            Finset.sum_congr rfl fun n _ ↦ ENNReal.ofReal_mul (by positivity)
          rw [hsum_eq]
  have hT₁_meas : Measurable T₁ := measurable_ennreal_tsum' fun n ↦ hD_meas (i + n)
  have hT₂_meas : Measurable T₂ :=
    Finset.measurable_sum _ fun n _ ↦ measurable_const.mul (hD_meas n)
  have ha_i : Summable (fun n ↦ a (i + n)) := by
    simpa [add_comm] using (summable_nat_add_iff i).mpr hsum
  have hInt₁ : ∫⁻ t, T₁ t ∂lam ≤ ENNReal.ofReal (C_dop * ∑' n : ℕ, a (i + n)) := by
    calc ∫⁻ t, T₁ t ∂lam
        = ∑' n : ℕ, ∫⁻ t, ENNReal.ofReal |Dseq t (i + n)| ∂lam :=
          lintegral_tsum fun n ↦ (hD_meas (i + n)).aemeasurable
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (C_dop * a (i + n)) :=
          ENNReal.tsum_le_tsum fun n ↦ hD_int (i + n)
      _ = ENNReal.ofReal (∑' n : ℕ, C_dop * a (i + n)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hC_dop (ha0 (i + n)))
            (ha_i.mul_left C_dop)).symm
      _ = ENNReal.ofReal (C_dop * ∑' n : ℕ, a (i + n)) := by rw [tsum_mul_left]
  have hInt₂ : ∫⁻ t, T₂ t ∂lam ≤
      ENNReal.ofReal (C_dop * ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * a n) := by
    calc ∫⁻ t, T₂ t ∂lam
        = ∑ n ∈ Finset.range i,
            ∫⁻ t, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (i - n)) * ENNReal.ofReal |Dseq t n| ∂lam :=
          lintegral_sum_finset _ fun n _ ↦ measurable_const.mul (hD_meas n)
      _ = ∑ n ∈ Finset.range i,
            ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (i - n)) * ∫⁻ t, ENNReal.ofReal |Dseq t n| ∂lam := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact lintegral_const_mul _ (hD_meas n)
      _ ≤ ∑ n ∈ Finset.range i,
            ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (i - n)) * ENNReal.ofReal (C_dop * a n) :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul' le_rfl (hD_int n)
      _ = ∑ n ∈ Finset.range i, ENNReal.ofReal (C_dop * ((4 : ℝ)⁻¹ ^ (i - n) * a n)) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ = ENNReal.ofReal (∑ n ∈ Finset.range i, C_dop * ((4 : ℝ)⁻¹ ^ (i - n) * a n)) :=
          (ENNReal.ofReal_sum_of_nonneg fun n _ ↦
            mul_nonneg hC_dop (mul_nonneg (by positivity) (ha0 n))).symm
      _ = ENNReal.ofReal (C_dop * ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * a n) := by
          rw [← Finset.mul_sum]
  have hInt₃ : ∫⁻ _t, T₃ ∂lam ≤ ENNReal.ofReal (C_init * (4 : ℝ)⁻¹ ^ i) := by
    rw [lintegral_const]
    calc T₃ * lam univ
        ≤ T₃ * ENNReal.ofReal W := mul_le_mul' le_rfl hlam_univ
      _ = ENNReal.ofReal (C_init * (4 : ℝ)⁻¹ ^ i) := by
          dsimp [T₃, C_init]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hT₁₂_meas : Measurable (fun t ↦ T₁ t + T₂ t) := hT₁_meas.add hT₂_meas
  calc ∫⁻ t, ENNReal.ofReal (Jseq t i) ∂lam
      ≤ ∫⁻ t, ENNReal.ofReal C_seq * (T₁ t + T₂ t + T₃) ∂lam := lintegral_mono_ae hae_bd
    _ = ENNReal.ofReal C_seq * ∫⁻ t, (T₁ t + T₂ t + T₃) ∂lam :=
        lintegral_const_mul _ (hT₁₂_meas.add measurable_const)
    _ = ENNReal.ofReal C_seq * ((∫⁻ t, T₁ t ∂lam) + (∫⁻ t, T₂ t ∂lam) + ∫⁻ _t, T₃ ∂lam) := by
        rw [lintegral_add_left hT₁₂_meas, lintegral_add_left hT₁_meas]
    _ ≤ ENNReal.ofReal C_seq *
          (ENNReal.ofReal (C_dop * ∑' n : ℕ, a (i + n)) +
           ENNReal.ofReal (C_dop * ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * a n) +
           ENNReal.ofReal (C_init * (4 : ℝ)⁻¹ ^ i)) :=
        mul_le_mul' le_rfl (add_le_add (add_le_add hInt₁ hInt₂) hInt₃)
    _ = ENNReal.ofReal (C_seq * (C_dop * ∑' n : ℕ, a (i + n) +
          C_dop * ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * a n +
          C_init * (4 : ℝ)⁻¹ ^ i)) := by
        have h10 : 0 ≤ C_dop * ∑' n : ℕ, a (i + n) :=
          mul_nonneg hC_dop (tsum_nonneg fun n ↦ ha0 (i + n))
        have h20 : 0 ≤ C_dop * ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * a n :=
          mul_nonneg hC_dop (Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) (ha0 n))
        have h30 : 0 ≤ C_init * (4 : ℝ)⁻¹ ^ i := by positivity
        rw [← ENNReal.ofReal_add h10 h20, ← ENNReal.ofReal_add (add_nonneg h10 h20) h30,
          ← ENNReal.ofReal_mul hC_seq]
    _ ≤ ENNReal.ofReal (C_seq * C_in * (∑' n : ℕ, a (i + n) +
          ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * a n +
          (4 : ℝ)⁻¹ ^ i)) := by
        apply ENNReal.ofReal_le_ofReal
        have h10 : 0 ≤ ∑' n : ℕ, a (i + n) := tsum_nonneg fun n ↦ ha0 (i + n)
        have h20 : 0 ≤ ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * a n :=
          Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) (ha0 n)
        have h30 : 0 ≤ (4 : ℝ)⁻¹ ^ i := by positivity
        have h1 : C_dop * ∑' n : ℕ, a (i + n) ≤ C_in * ∑' n : ℕ, a (i + n) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h10
        have h2 : C_dop * ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * a n ≤
            C_in * ∑ n ∈ Finset.range i, (4 : ℝ)⁻¹ ^ (i - n) * a n :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h20
        have h3 : C_init * (4 : ℝ)⁻¹ ^ i ≤ C_in * (4 : ℝ)⁻¹ ^ i :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h30
        rw [mul_assoc C_seq C_in]
        apply mul_le_mul_of_nonneg_left _ hC_seq
        rw [mul_add, mul_add]
        linarith

end KPlane
