-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FibInst
public import KPlaneVisibility.ScaleDefs
public import KPlaneVisibility.FirstComp
public import KPlaneVisibility.FibUpper
public import KPlaneVisibility.RatioPairing
public import KPlaneVisibility.FibMeas
public import KPlaneVisibility.SecondComp

/-!
# Selecting a scale for the count with planes

The same selection for the planes, with the bound for the lines at all scales.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-! ### Powers of two -/

private lemma ps_h (i : ℕ) (x : ℝ) : ((2 : ℝ)⁻¹ ^ i) ^ x = (2 : ℝ) ^ (-(i : ℝ) * x) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have h3 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
  have e : (2 : ℝ)⁻¹ ^ i = (2 : ℝ)⁻¹ ^ (i : ℝ) := (Real.rpow_natCast _ i).symm
  rw [e, ← Real.rpow_mul h3, Real.inv_rpow h2, ← Real.rpow_neg h2, neg_mul]

private lemma ps_pos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x

private lemma ps_mul (x y : ℝ) : (2 : ℝ) ^ x * (2 : ℝ) ^ y = (2 : ℝ) ^ (x + y) :=
  (Real.rpow_add (by norm_num) x y).symm

private lemma ps_le (i : ℕ) {x y : ℝ} (h : y ≤ x) :
    (2 : ℝ) ^ (-(i : ℝ) * x) ≤ (2 : ℝ) ^ (-(i : ℝ) * y) := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) i)
  linarith

private lemma ps_ge_of {i : ℕ} (hi : 0 < i) {x y : ℝ}
    (h : (2 : ℝ) ^ (-(i : ℝ) * x) ≤ (2 : ℝ) ^ (-(i : ℝ) * y)) : y ≤ x := by
  have h1 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have h2 : (i : ℝ) * y ≤ (i : ℝ) * x := by linarith
  exact le_of_mul_le_mul_left h2 hi'

private lemma ps_small {δ : ℝ} (hδ : 0 < δ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i : ℕ in atTop, C * (2 : ℝ) ^ (-(i : ℝ) * δ) < c := by
  have h : Tendsto (fun i : ℕ ↦ C * ((2 : ℝ) ^ (-δ)) ^ i) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (ps_pos _).le
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hδ))).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hc] with i hi
  have e : (2 : ℝ) ^ (-(i : ℝ) * δ) = ((2 : ℝ) ^ (-δ)) ^ i := by
    have e1 : ((2 : ℝ) ^ (-δ)) ^ i = ((2 : ℝ) ^ (-δ)) ^ (i : ℝ) := (Real.rpow_natCast _ i).symm
    rw [e1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [e]
  exact hi

private lemma ps_absorb {i : ℕ} {K ε : ℝ} (h : K * (2 : ℝ) ^ (-(i : ℝ) * ε) ≤ 1) (x : ℝ) :
    K * (2 : ℝ) ^ (-(i : ℝ) * x) ≤ (2 : ℝ) ^ (-(i : ℝ) * (x - ε)) := by
  have e : (2 : ℝ) ^ (-(i : ℝ) * x) =
      (2 : ℝ) ^ (-(i : ℝ) * ε) * (2 : ℝ) ^ (-(i : ℝ) * (x - ε)) := by
    rw [ps_mul]
    congr 1
    ring
  rw [e, ← mul_assoc]
  exact mul_le_of_le_one_left (ps_pos _).le h

/-- The mass of a cube is bounded below by the first comparison. -/
private lemma ps_lower {i : ℕ} {u m o c t p g : ℝ} (hg : 0 ≤ g)
    (h1 : m ^ g * o ≤ u * (2 : ℝ) ^ (-(i : ℝ) * t)) (hm : (2 : ℝ) ^ (-(i : ℝ) * c) ≤ m)
    (ho : (2 : ℝ) ^ (-(i : ℝ) * p) ≤ o) : (2 : ℝ) ^ (-(i : ℝ) * (c * g + p - t)) ≤ u := by
  have a : (2 : ℝ) ^ (-(i : ℝ) * (c * g)) ≤ m ^ g := by
    have e : (2 : ℝ) ^ (-(i : ℝ) * (c * g)) = ((2 : ℝ) ^ (-(i : ℝ) * c)) ^ g := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [e]
    exact Real.rpow_le_rpow (ps_pos _).le hm hg
  have b : (2 : ℝ) ^ (-(i : ℝ) * (c * g)) * (2 : ℝ) ^ (-(i : ℝ) * p) ≤
      u * (2 : ℝ) ^ (-(i : ℝ) * t) :=
    (mul_le_mul a ho (ps_pos _).le (Real.rpow_nonneg ((ps_pos _).le.trans hm) _)).trans h1
  have e : (2 : ℝ) ^ (-(i : ℝ) * (c * g + p - t)) * (2 : ℝ) ^ (-(i : ℝ) * t) =
      (2 : ℝ) ^ (-(i : ℝ) * (c * g)) * (2 : ℝ) ^ (-(i : ℝ) * p) := by
    rw [ps_mul, ps_mul]
    congr 1
    ring
  exact le_of_mul_le_mul_right (e.le.trans b) (ps_pos _)

private lemma ps_bin {i : ℕ} (hi : 0 < i) {ε t₁ T : ℝ} (hε : 0 < ε)
    (h1 : (2 : ℝ) ^ (-(i : ℝ) * t₁) ≤ T) (h2 : T ≤ 1) :
    ∃ k ∈ Finset.range (⌊t₁ / ε⌋₊ + 1),
      (2 : ℝ) ^ (-(i : ℝ) * ((k : ℝ) * ε + ε)) ≤ T ∧
        T ≤ (2 : ℝ) ^ (-(i : ℝ) * ((k : ℝ) * ε - ε)) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hT : 0 < T := lt_of_lt_of_le (ps_pos _) h1
  have hL : (2 : ℝ) ^ Real.logb 2 T = T := Real.rpow_logb (by norm_num) (by norm_num) hT
  have hL0 : Real.logb 2 T ≤ 0 := Real.logb_nonpos (by norm_num) hT.le h2
  have hL1 : -(i : ℝ) * t₁ ≤ Real.logb 2 T :=
    (Real.le_logb_iff_rpow_le (by norm_num) hT).2 h1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = -Real.logb 2 T / i := ⟨_, rfl⟩
  have hti : t * i = -Real.logb 2 T := by
    rw [ht]
    exact div_mul_cancel₀ _ hi'.ne'
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (by linarith) hi'.le
  have ht1 : t ≤ t₁ := by
    rw [ht, div_le_iff₀ hi']
    linarith
  have hk1 : ((⌊t / ε⌋₊ : ℕ) : ℝ) * ε ≤ t :=
    (le_div_iff₀ hε).1 (Nat.floor_le (div_nonneg ht0 hε.le))
  have hk2 : t < (((⌊t / ε⌋₊ : ℕ) : ℝ) + 1) * ε := (div_lt_iff₀ hε).1 (Nat.lt_floor_add_one _)
  refine ⟨⌊t / ε⌋₊, ?_, ?_, ?_⟩
  · exact Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right ht1 hε.le)))
  · refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hL.le
    have := mul_le_mul_of_nonneg_left hk2.le hi'.le
    linarith
  · refine le_trans hL.ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have h3 : ((⌊t / ε⌋₊ : ℕ) : ℝ) * ε - ε ≤ t := by linarith
    have := mul_le_mul_of_nonneg_left h3 hi'.le
    linarith

/-! ### Polynomially small sequences -/

private lemma ps_poly_add {P Q : ℕ → ℝ≥0∞} (hP : PolyExc P) (hQ : PolyExc Q) :
    PolyExc fun i ↦ P i + Q i := by
  obtain ⟨κ₁, C₁, h1, hP⟩ := hP
  obtain ⟨κ₂, C₂, h2, hQ⟩ := hQ
  refine ⟨min κ₁ κ₂, |C₁| + |C₂|, lt_min h1 h2, fun i ↦ ?_⟩
  have key : ∀ κ C : ℝ, min κ₁ κ₂ ≤ κ → C * (2 : ℝ) ^ (-(i : ℝ) * κ) ≤
      |C| * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂) := fun κ C h ↦
    mul_le_mul (le_abs_self C) (ps_le i h) (ps_pos _).le (abs_nonneg C)
  have n1 : 0 ≤ |C₁| * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂) := mul_nonneg (abs_nonneg _) (ps_pos _).le
  have n2 : 0 ≤ |C₂| * (2 : ℝ) ^ (-(i : ℝ) * min κ₁ κ₂) := mul_nonneg (abs_nonneg _) (ps_pos _).le
  rw [add_mul, ENNReal.ofReal_add n1 n2]
  exact add_le_add ((hP i).trans (ENNReal.ofReal_le_ofReal (key _ _ (min_le_left _ _))))
    ((hQ i).trans (ENNReal.ofReal_le_ofReal (key _ _ (min_le_right _ _))))

private lemma ps_poly_small {P : ℕ → ℝ≥0∞} (hP : PolyExc P) : ∃ κ : ℝ, 0 < κ ∧
    ∀ η : ℝ, η < κ → ∀ c : ℝ, 0 < c → ∀ᶠ i : ℕ in atTop,
      P i ≤ ENNReal.ofReal (c * (2 : ℝ) ^ (-(i : ℝ) * η)) := by
  obtain ⟨κ, C, hκ, h⟩ := hP
  refine ⟨κ, hκ, fun η hη c hc ↦ ?_⟩
  filter_upwards [ps_small (sub_pos.2 hη) C hc] with i hi
  refine (h i).trans (ENNReal.ofReal_le_ofReal ?_)
  have e : (2 : ℝ) ^ (-(i : ℝ) * κ) =
      (2 : ℝ) ^ (-(i : ℝ) * (κ - η)) * (2 : ℝ) ^ (-(i : ℝ) * η) := by
    rw [ps_mul]
    congr 1
    ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi.le (ps_pos _).le

/-! ### Coordinates and cells -/

section Cells

variable {k m : ℕ}

private lemma ps_norm {n : ℕ} (v : E n) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i, |v i| ≤ t) :
    ‖v‖ ≤ (n : ℝ) * t := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hn ht, ?_⟩
  have h1 : ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin n, t ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have h2 : ∑ _i : Fin n, t ^ 2 = (n : ℝ) * t ^ 2 := by simp
  have h3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) n
  rw [mul_pow]
  exact (h1.trans h2.le).trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg t))

private lemma ps_c1 (z : Z k m) (j : Fin k) : |z.1 j| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le z.1 j).trans (norm_prod_le_iff.1 le_rfl).1

private lemma ps_c2 (z : Z k m) (j : Fin m) : |z.2 j| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le z.2 j).trans (norm_prod_le_iff.1 le_rfl).2

private lemma ps_hpos (i : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity

private lemma ps_pow (i : ℕ) : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]

/-- The corner of the cube with index `q`. -/
private noncomputable def psCorner (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) : Z k m :=
  (WithLp.toLp 2 fun j ↦ (2 : ℝ)⁻¹ ^ i * (q.1 j : ℝ), WithLp.toLp 2 fun j ↦ (2 : ℝ)⁻¹ ^ i * (q.2 j : ℝ))

private lemma ps_fl (i : ℕ) (a : ℝ) (q : ℤ) :
    ⌊(2 : ℝ) ^ i * (a + (2 : ℝ)⁻¹ ^ i * (q : ℝ))⌋ = ⌊(2 : ℝ) ^ i * a⌋ + q := by
  have e : (2 : ℝ) ^ i * (a + (2 : ℝ)⁻¹ ^ i * (q : ℝ)) = (2 : ℝ) ^ i * a + (q : ℝ) := by
    calc (2 : ℝ) ^ i * (a + (2 : ℝ)⁻¹ ^ i * (q : ℝ))
        = (2 : ℝ) ^ i * a + ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) * (q : ℝ) := by ring
      _ = (2 : ℝ) ^ i * a + (q : ℝ) := by rw [ps_pow, one_mul]
  rw [e, Int.floor_add_intCast]

private lemma ps_cell_add (i : ℕ) (p : Z k m) (e : (Fin k → ℤ) × (Fin m → ℤ)) :
    cell i (p + psCorner i e) = cell i p + e :=
  Prod.ext (funext fun j ↦ ps_fl i (p.1 j) (e.1 j)) (funext fun j ↦ ps_fl i (p.2 j) (e.2 j))

private lemma ps_cell_corner (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    cell i (psCorner i q : Z k m) = q := by
  have c : ∀ n : ℤ, ⌊(2 : ℝ) ^ i * ((2 : ℝ)⁻¹ ^ i * (n : ℝ))⌋ = n := by
    intro n
    rw [← mul_assoc, ps_pow, one_mul, Int.floor_intCast]
  exact Prod.ext (funext fun j ↦ c (q.1 j)) (funext fun j ↦ c (q.2 j))

private lemma ps_near {i : ℕ} {y z : Z k m} (h : cell i y = cell i z) :
    ‖z - y‖ ≤ ((k : ℝ) + m) * (2 : ℝ)⁻¹ ^ i := by
  have hp := ps_hpos i
  have c : ∀ a b : ℝ, ⌊(2 : ℝ) ^ i * a⌋ = ⌊(2 : ℝ) ^ i * b⌋ → |b - a| ≤ (2 : ℝ)⁻¹ ^ i := by
    intro a b hab
    have h1 := (Int.abs_sub_lt_one_of_floor_eq_floor hab.symm).le
    have e : b - a = (2 : ℝ)⁻¹ ^ i * ((2 : ℝ) ^ i * b - (2 : ℝ) ^ i * a) := by
      calc b - a = ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) * (b - a) := by rw [ps_pow, one_mul]
        _ = (2 : ℝ)⁻¹ ^ i * ((2 : ℝ) ^ i * b - (2 : ℝ) ^ i * a) := by ring
    rw [e, abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have h1 : ‖(z - y).1‖ ≤ (k : ℝ) * (2 : ℝ)⁻¹ ^ i := by
      refine ps_norm _ hp.le fun j ↦ ?_
      have := c (y.1 j) (z.1 j) (congrFun (congrArg Prod.fst h) j)
      exact this
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)
  · have h1 : ‖(z - y).2‖ ≤ (m : ℝ) * (2 : ℝ)⁻¹ ^ i := by
      refine ps_norm _ hp.le fun j ↦ ?_
      have := c (y.2 j) (z.2 j) (congrFun (congrArg Prod.snd h) j)
      exact this
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)

/-- Indices with entries in `[-n, n]`. -/
private def psIx (k m n : ℕ) : Finset ((Fin k → ℤ) × (Fin m → ℤ)) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ
    (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(n : ℤ)) (n : ℤ))

private lemma ps_mem_ix {n : ℕ} {q : (Fin k → ℤ) × (Fin m → ℤ)} : q ∈ psIx k m n ↔
    (∀ j, -(n : ℤ) ≤ q.1 j ∧ q.1 j ≤ n) ∧ ∀ j, -(n : ℤ) ≤ q.2 j ∧ q.2 j ≤ n := by
  simp only [psIx, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma ps_card (n : ℕ) : (psIx 3 2 n).card = (2 * n + 1) ^ 5 := by
  have h : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  rw [psIx, Finset.card_product, Fintype.card_piFinset_const, Fintype.card_piFinset_const, h]
  ring

private lemma ps_ix_cell {i n : ℕ} {N : ℝ} (hn : (n : ℝ) = (2 : ℝ) ^ i * N) {z : Z k m}
    (hz : ‖z‖ ≤ N) : cell i z ∈ psIx k m n := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have c : ∀ a : ℝ, |a| ≤ N → -(n : ℤ) ≤ ⌊(2 : ℝ) ^ i * a⌋ ∧ ⌊(2 : ℝ) ^ i * a⌋ ≤ (n : ℤ) := by
    intro a ha
    obtain ⟨h3, h4⟩ := abs_le.1 ha
    have h5 := mul_le_mul_of_nonneg_left h3 h2.le
    have h6 := mul_le_mul_of_nonneg_left h4 h2.le
    constructor
    · rw [Int.le_floor]
      push_cast
      rw [hn]
      linarith
    · have h7 : ((⌊(2 : ℝ) ^ i * a⌋ : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by
        rw [Int.cast_natCast, hn]
        exact (Int.floor_le _).trans h6
      exact Int.cast_le.1 h7
  exact ps_mem_ix.2 ⟨fun j ↦ c _ ((ps_c1 z j).trans hz), fun j ↦ c _ ((ps_c2 z j).trans hz)⟩

private lemma ps_adj {i n : ℕ} {p p' : Z k m} (h : ‖p' - p‖ ≤ (n : ℝ) * (2 : ℝ)⁻¹ ^ i) :
    ∃ e ∈ psIx k m (n + 1), cell i p' = cell i p + e := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have c : ∀ a b : ℝ, |b - a| ≤ (n : ℝ) * (2 : ℝ)⁻¹ ^ i →
      -((n + 1 : ℕ) : ℤ) ≤ ⌊(2 : ℝ) ^ i * b⌋ - ⌊(2 : ℝ) ^ i * a⌋ ∧
        ⌊(2 : ℝ) ^ i * b⌋ - ⌊(2 : ℝ) ^ i * a⌋ ≤ ((n + 1 : ℕ) : ℤ) := by
    intro a b hab
    obtain ⟨h3, h4⟩ := abs_le.1 hab
    have e : (2 : ℝ) ^ i * ((n : ℝ) * (2 : ℝ)⁻¹ ^ i) = n := by
      calc (2 : ℝ) ^ i * ((n : ℝ) * (2 : ℝ)⁻¹ ^ i)
          = ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) * n := by ring
        _ = n := by rw [ps_pow, one_mul]
    have h5 := mul_le_mul_of_nonneg_left h3 h2.le
    have h6 := mul_le_mul_of_nonneg_left h4 h2.le
    rw [mul_neg, e, mul_sub] at h5
    rw [e, mul_sub] at h6
    have f1 := Int.floor_le ((2 : ℝ) ^ i * b)
    have f2 := Int.lt_floor_add_one ((2 : ℝ) ^ i * b)
    have f3 := Int.floor_le ((2 : ℝ) ^ i * a)
    have f4 := Int.lt_floor_add_one ((2 : ℝ) ^ i * a)
    constructor
    · refine (Int.cast_le (R := ℝ)).1 ?_
      push_cast
      linarith
    · refine (Int.cast_le (R := ℝ)).1 ?_
      push_cast
      linarith
  refine ⟨cell i p' - cell i p, ps_mem_ix.2 ⟨fun j ↦ ?_, fun j ↦ ?_⟩, (add_sub_cancel _ _).symm⟩
  · have := c (p.1 j) (p'.1 j) ((ps_c1 (p' - p) j).trans h)
    exact this
  · have := c (p.2 j) (p'.2 j) ((ps_c2 (p' - p) j).trans h)
    exact this

private lemma ps_mc {n : ℕ} (j : Fin n) : Measurable fun x : E n ↦ x j := by
  have h : Continuous fun x : E n ↦ x j := by fun_prop
  exact h.measurable

private lemma ps_meas_cell (i : ℕ) : Measurable (cell i : Z k m → (Fin k → ℤ) × (Fin m → ℤ)) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun j ↦ ?_) (measurable_pi_iff.2 fun j ↦ ?_)
  · exact Int.measurable_floor.comp (((ps_mc j).comp measurable_fst).const_mul ((2 : ℝ) ^ i))
  · exact Int.measurable_floor.comp (((ps_mc j).comp measurable_snd).const_mul ((2 : ℝ) ^ i))

private lemma ps_meas_cube (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet (cube i q : Set (Z k m)) := by
  have e : (cube i q : Set (Z k m)) = cell i ⁻¹' {q} := by
    ext z
    exact Iff.rfl
  rw [e]
  exact ps_meas_cell i (measurableSet_singleton q)

private lemma ps_meas_cm (i : ℕ) (μ : Measure (Z k m)) : Measurable (cm i μ) :=
  (measurable_of_countable fun q : (Fin k → ℤ) × (Fin m → ℤ) ↦ μ.real (cube i q)).comp
    (ps_meas_cell i)

/-- Cubes with different indices inside a set. -/
private lemma ps_sum_le (ν : Measure (Z k m)) [IsFiniteMeasure ν] (i : ℕ) (S : Finset (Z k m))
    (hinj : ∀ x ∈ S, ∀ y ∈ S, cell i x = cell i y → x = y) (T : Set (Z k m))
    (hT : ∀ x ∈ S, cube i (cell i x) ⊆ T) :
    ∑ x ∈ S, ν.real (cube i (cell i x)) ≤ ν.real T := by
  have hd : PairwiseDisjoint (↑S : Set (Z k m)) fun x : Z k m ↦ (cube i (cell i x) : Set (Z k m)) := by
    intro x hx y hy hxy
    show Disjoint (cube i (cell i x) : Set (Z k m)) (cube i (cell i y))
    refine Set.disjoint_left.2 fun z hz hz' ↦ hxy ?_
    have h1 : cell i z = cell i x := hz
    have h2 : cell i z = cell i y := hz'
    exact hinj x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) (h1.symm.trans h2)
  have h := measureReal_biUnion_finset (μ := ν) hd (fun x _ ↦ ps_meas_cube i (cell i x))
    (fun x _ ↦ measure_ne_top _ _)
  exact h.symm.le.trans (measureReal_mono (Set.iUnion₂_subset hT) (measure_ne_top _ _))

/-- Markov's inequality for the masses of the cubes near a point. -/
private lemma ps_markov (ω : Measure (Z k m)) [IsFiniteMeasure ω] (i : ℕ)
    (S : Finset ((Fin k → ℤ) × (Fin m → ℤ))) {M : ℝ} (hM : 0 < M) :
    ω {p | M * cm i ω p < ∑ e ∈ S, cm i ω (p + psCorner i e)} ≤
      ENNReal.ofReal M⁻¹ * ((S.card : ℝ≥0∞) * ω univ) := by
  obtain ⟨ν, hν⟩ : ∃ ν : Measure ((Fin k → ℤ) × (Fin m → ℤ)), ν = ω.map (cell i) := ⟨_, rfl⟩
  have hν1 : ∀ q, ν {q} = ω (cube i q) := by
    intro q
    rw [hν, Measure.map_apply (ps_meas_cell i) (measurableSet_singleton q)]
    rfl
  have hr : ∀ q, ν {q} = ENNReal.ofReal (ω.real (cube i q)) := by
    intro q
    rw [hν1, ofReal_measureReal (measure_ne_top _ _)]
  have hu : ∑' q, ν {q} = ω univ := by
    have h := Measure.tsum_indicator_apply_singleton ν univ MeasurableSet.univ
    simp only [Set.indicator_univ] at h
    rw [h, hν, Measure.map_apply (ps_meas_cell i) MeasurableSet.univ, Set.preimage_univ]
  have he : ∀ e, ∑' q, ν {q + e} = ω univ := fun e ↦
    (Equiv.tsum_eq (Equiv.addRight e) (fun q ↦ ν {q})).trans hu
  obtain ⟨B, hBd⟩ : ∃ B : Set ((Fin k → ℤ) × (Fin m → ℤ)),
      B = {q | M * ω.real (cube i q) < ∑ e ∈ S, ω.real (cube i (q + e))} := ⟨_, rfl⟩
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hS : {p | M * cm i ω p < ∑ e ∈ S, cm i ω (p + psCorner i e)} = cell i ⁻¹' B := by
    rw [hBd]
    ext p
    show (M * ω.real (cube i (cell i p)) <
        ∑ e ∈ S, ω.real (cube i (cell i (p + psCorner i e)))) ↔
      (M * ω.real (cube i (cell i p)) < ∑ e ∈ S, ω.real (cube i (cell i p + e)))
    simp only [ps_cell_add]
  have hpt : ∀ q, B.indicator (fun q ↦ ν {q}) q ≤ ENNReal.ofReal M⁻¹ * ∑ e ∈ S, ν {q + e} := by
    intro q
    by_cases hq : q ∈ B
    · rw [Set.indicator_of_mem hq]
      have hq' : M * ω.real (cube i q) < ∑ e ∈ S, ω.real (cube i (q + e)) := by
        rw [hBd] at hq
        exact hq
      simp only [hr]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ measureReal_nonneg),
        ← ENNReal.ofReal_mul (inv_nonneg.2 hM.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_mul_eq_div, le_div_iff₀ hM]
      linarith
    · rw [Set.indicator_of_notMem hq]
      simp
  calc ω {p | M * cm i ω p < ∑ e ∈ S, cm i ω (p + psCorner i e)}
      = ν B := by rw [hS, hν, Measure.map_apply (ps_meas_cell i) hB]
    _ = ∑' q, B.indicator (fun q ↦ ν {q}) q :=
        (Measure.tsum_indicator_apply_singleton ν B hB).symm
    _ ≤ ∑' q, ENNReal.ofReal M⁻¹ * ∑ e ∈ S, ν {q + e} := ENNReal.tsum_le_tsum hpt
    _ = ENNReal.ofReal M⁻¹ * ∑ e ∈ S, ∑' q, ν {q + e} := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
    _ = ENNReal.ofReal M⁻¹ * ((S.card : ℝ≥0∞) * ω univ) := by
        rw [Finset.sum_congr rfl fun e _ ↦ he e, Finset.sum_const, nsmul_eq_mul]

end Cells
/-! ### Consequences of the data -/

section Data

variable {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {d b C₀ : ℝ}

private lemma ps_compl (hD : FiveData K σ d b C₀) (A : Mat 3 2) : σ A Kᶜ = 0 := by
  obtain ⟨F, _, hFs, h0⟩ := hD.test.carrier A
  refine measure_mono_null (Set.compl_subset_compl.2 fun z hz ↦ ?_) h0
  have h : z ∈ K ∧ ∀ w ∈ K, PA A w = PA A z → w = z := hFs hz
  exact h.1

private lemma ps_avg_compl (hD : FiveData K σ d b C₀) : avg σ Kᶜ = 0 := by
  have hm : MeasurableSet Kᶜ := hD.compact.isClosed.measurableSet.compl
  calc avg σ Kᶜ = ∫⁻ A in box 3 2 1, σ A Kᶜ := Measure.bind_apply hm σ.measurable.aemeasurable
    _ = ∫⁻ _A in box 3 2 1, (0 : ℝ≥0∞) := lintegral_congr fun A ↦ ps_compl hD A
    _ = 0 := lintegral_zero

private lemma ps_N (hD : FiveData K σ d b C₀) : ∃ N : ℕ, 1 ≤ N ∧ ∀ z ∈ K, ‖z‖ ≤ (N : ℝ) := by
  obtain ⟨M, hM⟩ := hD.compact.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (max M 1)
  refine ⟨N, ?_, fun z hz ↦ (hM z hz).trans ((le_max_left _ _).trans hN)⟩
  have h : (1 : ℝ) ≤ N := (le_max_right _ _).trans hN
  exact_mod_cast h

private lemma ps_avg_fin (hD : FiveData K σ d b C₀) : IsFiniteMeasure (avg σ) := by
  obtain ⟨N, hN1, hN⟩ := ps_N hD
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hs : (univ : Set (Z 3 2)) ⊆ Metric.closedBall 0 (N : ℝ) ∪ Kᶜ := by
    intro z _
    by_cases hz : z ∈ K
    · exact Or.inl (mem_closedBall_zero_iff.2 (hN z hz))
    · exact Or.inr hz
  refine ⟨(measure_mono hs).trans_lt ((measure_union_le _ _).trans_lt ?_)⟩
  rw [ps_avg_compl hD, add_zero]
  exact (hD.source 0 _ hN0).trans_lt ENNReal.ofReal_lt_top

private lemma ps_light (hD : FiveData K σ d b C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ) (t : ℝ), 0 ≤ t →
    avg σ {z | cm i (avg σ) z < t} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ ((i : ℝ) * 5) * t) := by
  have := ps_avg_fin hD
  obtain ⟨N, hN1, hN⟩ := ps_N hD
  refine ⟨(3 * (N : ℝ)) ^ 5, by positivity, fun i t ht ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ i * N := ⟨_, rfl⟩
  have hn' : (n : ℝ) = (2 : ℝ) ^ i * N := by
    rw [hn]
    push_cast
    ring
  have hn1 : (1 : ℝ) ≤ n := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [hn']
    nlinarith
  have hsub : {z | cm i (avg σ) z < t} ⊆ Kᶜ ∪ ⋃ q ∈ psIx 3 2 n,
      {z : Z 3 2 | cell i z = q ∧ (avg σ).real (cube i q) < t} := by
    intro z hz
    have hz' : cm i (avg σ) z < t := hz
    by_cases hK : z ∈ K
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨cell i z, ps_ix_cell hn' (hN z hK), ⟨rfl, hz'⟩⟩)
    · exact Or.inl hK
  have hone : ∀ q, avg σ {z : Z 3 2 | cell i z = q ∧ (avg σ).real (cube i q) < t} ≤
      ENNReal.ofReal t := by
    intro q
    by_cases hq : (avg σ).real (cube i q) < t
    · have h1 : {z : Z 3 2 | cell i z = q ∧ (avg σ).real (cube i q) < t} ⊆ cube i q := by
        intro z hz
        have h2 : cell i z = q ∧ (avg σ).real (cube i q) < t := hz
        exact h2.1
      calc avg σ {z : Z 3 2 | cell i z = q ∧ (avg σ).real (cube i q) < t}
          ≤ avg σ (cube i q) := measure_mono h1
        _ = ENNReal.ofReal ((avg σ).real (cube i q)) :=
            (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hq.le
    · have h1 : {z : Z 3 2 | cell i z = q ∧ (avg σ).real (cube i q) < t} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
        have h2 : cell i z = q ∧ (avg σ).real (cube i q) < t := hz
        exact hq h2.2
      rw [h1, measure_empty]
      simp
  have hc : (((psIx 3 2 n).card : ℕ) : ℝ) ≤ (3 * (N : ℝ)) ^ 5 * (2 : ℝ) ^ ((i : ℝ) * 5) := by
    have e : (2 : ℝ) ^ ((i : ℝ) * 5) = ((2 : ℝ) ^ i) ^ 5 := by
      have e1 : (i : ℝ) * 5 = ((i * 5 : ℕ) : ℝ) := by push_cast; ring
      rw [e1, Real.rpow_natCast, pow_mul]
    rw [ps_card, e]
    push_cast
    calc (2 * (n : ℝ) + 1) ^ 5 ≤ (3 * (n : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 5
      _ = (3 * (N : ℝ)) ^ 5 * ((2 : ℝ) ^ i) ^ 5 := by rw [hn']; ring
  calc avg σ {z | cm i (avg σ) z < t}
      ≤ avg σ Kᶜ + ∑ q ∈ psIx 3 2 n,
          avg σ {z : Z 3 2 | cell i z = q ∧ (avg σ).real (cube i q) < t} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    _ ≤ 0 + ∑ _q ∈ psIx 3 2 n, ENNReal.ofReal t :=
        add_le_add (ps_avg_compl hD).le (Finset.sum_le_sum fun q _ ↦ hone q)
    _ = ENNReal.ofReal ((((psIx 3 2 n).card : ℕ) : ℝ) * t) := by
        rw [zero_add, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc ht)

end Data

/-! ### Events -/

section Events

variable {j l : ℕ} {Θ : Type} [MeasurableSpace Θ]

private def evA (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (d a ε : ℝ)
    (i : ℕ) (θ : Θ) (_B : Mat l 2) (z : Z 3 2) : Prop :=
  cm i (F.fib σ θ) z * (2 : ℝ) ^ (-(i : ℝ) * ((l : ℝ) + 2 - ε)) <
    cm i (avg σ) z ^ (1 - (d + a - 2 * ((l : ℝ) + 2)) / (2 * d)) *
      cm i (F.out σ θ) (F.quo θ z)

private def evB (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (a b ε : ℝ)
    (i : ℕ) (θ : Θ) (B : Mat l 2) (z : Z 3 2) : Prop :=
  cm i (F.psi σ θ B) (F.quo θ z) * (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε)) <
    cm i (F.out σ θ) (F.quo θ z)

private def evC (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (p : ℝ)
    (i : ℕ) (θ : Θ) (_B : Mat l 2) (z : Z 3 2) : Prop :=
  (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)

private def evD (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (c : ℝ)
    (i : ℕ) (θ : Θ) (_B : Mat l 2) (z : Z 3 2) : Prop :=
  (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (F.fib σ θ) z

private def evE (_F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (c : ℝ)
    (i : ℕ) (_θ : Θ) (_B : Mat l 2) (z : Z 3 2) : Prop :=
  cm i (avg σ) z < (2 : ℝ) ^ (-(i : ℝ) * c)

private def evN (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (S : Finset ((Fin l → ℤ) × (Fin 2 → ℤ))) (ε : ℝ)
    (i : ℕ) (θ : Θ) (_B : Mat l 2) (z : Z 3 2) : Prop :=
  (2 : ℝ) ^ ((i : ℝ) * ε) * cm i (F.out σ θ) (F.quo θ z) <
    ∑ e ∈ S, cm i (F.out σ θ) (F.quo θ z + psCorner i e)

private def evP (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (S : Finset ((Fin l → ℤ) × (Fin 2 → ℤ))) (ε : ℝ)
    (i : ℕ) (θ : Θ) (B : Mat l 2) (z : Z 3 2) : Prop :=
  (2 : ℝ) ^ ((i : ℝ) * ε) * cm i (F.psi σ θ B) (F.quo θ z) <
    ∑ e ∈ S, cm i (F.psi σ θ B) (F.quo θ z + psCorner i e)

variable {F : Fib j l Θ} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}

private lemma ps_m1 (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    (i : ℕ) : Measurable fun p : (Θ × Mat l 2) × Z 3 2 ↦ cm i (F.fib σ p.1.1) p.2 := by
  have hp : Measurable fun p : (Θ × Mat l 2) × Z 3 2 ↦ (p.1.1, p.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have h := (measurable_cm_fib hF hσ h0 i).comp hp
  exact h

private lemma ps_mq (hF : IsFib F) :
    Measurable fun p : (Θ × Mat l 2) × Z 3 2 ↦ F.quo p.1.1 p.2 :=
  hF.quo_meas.comp (measurable_fst.fst.prodMk measurable_snd)

private lemma ps_m2 (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    (i : ℕ) : Measurable fun p : (Θ × Mat l 2) × Z 3 2 ↦ cm i (F.out σ p.1.1) (F.quo p.1.1 p.2) :=
  (measurable_cm_out hF hσ h0 i).comp (measurable_fst.fst.prodMk (ps_mq hF))

private lemma ps_m3 (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (i : ℕ) :
    Measurable fun p : (Θ × Mat l 2) × Z 3 2 ↦ cm i (F.psi σ p.1.1 p.1.2) (F.quo p.1.1 p.2) :=
  (measurable_cm_psi hF hσ i).comp (measurable_fst.prodMk (ps_mq hF))

private lemma ps_msA (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    (d a ε : ℝ) (i : ℕ) :
    MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | evA F σ d a ε i p.1.1 p.1.2 p.2} := by
  unfold evA
  exact measurableSet_lt ((ps_m1 hF hσ h0 i).mul_const _)
    ((((ps_meas_cm i (avg σ)).comp measurable_snd).pow_const _).mul (ps_m2 hF hσ h0 i))

private lemma ps_msB (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    (a b ε : ℝ) (i : ℕ) :
    MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | evB F σ a b ε i p.1.1 p.1.2 p.2} := by
  unfold evB
  exact measurableSet_lt ((ps_m3 hF hσ i).mul_const _) (ps_m2 hF hσ h0 i)

private lemma ps_msC (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    (p : ℝ) (i : ℕ) :
    MeasurableSet {q : (Θ × Mat l 2) × Z 3 2 | evC F σ p i q.1.1 q.1.2 q.2} := by
  unfold evC
  exact measurableSet_lt measurable_const (ps_m2 hF hσ h0 i)

private lemma ps_msD (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    (c : ℝ) (i : ℕ) :
    MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | evD F σ c i p.1.1 p.1.2 p.2} := by
  unfold evD
  exact measurableSet_lt measurable_const (ps_m1 hF hσ h0 i)

private lemma ps_msE (c : ℝ) (i : ℕ) :
    MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | evE F σ c i p.1.1 p.1.2 p.2} := by
  unfold evE
  exact measurableSet_lt ((ps_meas_cm i (avg σ)).comp measurable_snd) measurable_const

private lemma ps_msN' (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    (S : Finset ((Fin l → ℤ) × (Fin 2 → ℤ))) (ε : ℝ) (i : ℕ) :
    MeasurableSet {p : Θ × Z 3 2 | evN F σ S ε i p.1 0 p.2} := by
  unfold evN
  refine measurableSet_lt (Measurable.const_mul ?_ _) (Finset.measurable_fun_sum S fun e _ ↦ ?_)
  · exact (measurable_cm_out hF hσ h0 i).comp (measurable_fst.prodMk hF.quo_meas)
  · exact (measurable_cm_out hF hσ h0 i).comp (measurable_fst.prodMk (hF.quo_meas.add_const _))

private lemma ps_msN (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    (S : Finset ((Fin l → ℤ) × (Fin 2 → ℤ))) (ε : ℝ) (i : ℕ) :
    MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | evN F σ S ε i p.1.1 p.1.2 p.2} := by
  have hp : Measurable fun p : (Θ × Mat l 2) × Z 3 2 ↦ (p.1.1, p.2) :=
    measurable_fst.fst.prodMk measurable_snd
  exact hp (ps_msN' hF hσ h0 S ε i)

private lemma ps_msP (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (S : Finset ((Fin l → ℤ) × (Fin 2 → ℤ))) (ε : ℝ) (i : ℕ) :
    MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | evP F σ S ε i p.1.1 p.1.2 p.2} := by
  unfold evP
  refine measurableSet_lt ((ps_m3 hF hσ i).const_mul _) (Finset.measurable_fun_sum S fun e _ ↦ ?_)
  have hp : Measurable fun p : (Θ × Mat l 2) × Z 3 2 ↦ (p.1, F.quo p.1.1 p.2 + psCorner i e) :=
    measurable_fst.prodMk ((ps_mq hF).add_const _)
  have h := (measurable_cm_psi hF hσ i).comp hp
  exact h

/-- One exceptional event is split off. -/
private lemma ps_split (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) {A : Θ → Mat l 2 → Z 3 2 → Prop}
    (hA : MeasurableSet {p : (Θ × Mat l 2) × Z 3 2 | A p.1.1 p.1.2 p.2})
    (X : Θ → Mat l 2 → Z 3 2 → Prop) :
    F.prob σ X ≤ F.prob σ A + F.prob σ (fun θ B z ↦ X θ B z ∧ ¬ A θ B z) := by
  refine (prob_mono (Ev' := fun θ B z ↦ A θ B z ∨ (X θ B z ∧ ¬ A θ B z)) fun θ B z h ↦ ?_).trans
    (prob_or hF hσ hA)
  by_cases hq : A θ B z
  · exact Or.inl hq
  · exact Or.inr ⟨h, hq⟩

private lemma ps_nice (hF : IsFib F) {K : Set (Z 3 2)} (hK : ∀ A, σ A Kᶜ = 0)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (Ev : Θ → Mat l 2 → Z 3 2 → Prop) :
    F.prob σ Ev ≤ F.prob σ (fun θ B z ↦
      Ev θ B z ∧ θ ∈ F.good ∧ F.join θ B ∈ box 3 2 1 ∧ z ∈ K) := by
  have hg : ∀ᵐ θ ∂F.dir, θ ∈ F.good := ae_iff.2 hF.dir_good
  refine lintegral_mono_ae ?_
  filter_upwards [hg] with θ hθ
  refine lintegral_mono fun B ↦ ?_
  show σ (F.join θ B) {z | Ev θ B z} ≤
    σ (F.join θ B) {z | Ev θ B z ∧ θ ∈ F.good ∧ F.join θ B ∈ box 3 2 1 ∧ z ∈ K}
  by_cases hJ : F.join θ B ∈ box 3 2 1
  · have hs : {z | Ev θ B z} ⊆
        {z | Ev θ B z ∧ θ ∈ F.good ∧ F.join θ B ∈ box 3 2 1 ∧ z ∈ K} ∪ Kᶜ := by
      intro z hz
      have hz' : Ev θ B z := hz
      by_cases hk : z ∈ K
      · exact Or.inl ⟨hz', hθ, hJ, hk⟩
      · exact Or.inr hk
    refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
    rw [hK, add_zero]
  · rw [h0 _ hJ]
    simp

private lemma ps_fib_apply (hF : IsFib F) (θ : Θ) {S : Set (Z 3 2)} (hS : MeasurableSet S) :
    F.fib σ θ S = ∫⁻ B : Mat l 2, σ (F.join θ B) S :=
  Measure.bind_apply hS (σ.measurable.comp (hF.join_cont θ).measurable).aemeasurable

private lemma ps_fib_fin (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) {θ : Θ} (hθ : θ ∈ F.good) :
    IsFiniteMeasure (F.fib σ θ) :=
  ⟨(fib_univ_le hF hσ h0 hθ).1.trans_lt (by norm_num)⟩

private lemma ps_fib_real (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1) (θ : Θ) {S : Set (Z 3 2)}
    (hS : MeasurableSet S) :
    ∫ B : Mat l 2, (σ (F.join θ B)).real S = (F.fib σ θ).real S := by
  have hm : Measurable fun B : Mat l 2 ↦ σ (F.join θ B) S :=
    (σ.measurable_coe hS).comp (hF.join_cont θ).measurable
  have h := integral_toReal (μ := (volume : Measure (Mat l 2))) hm.aemeasurable
    (ae_of_all _ fun B ↦
      ((measure_mono (subset_univ S)).trans (hσ (F.join θ B))).trans_lt ENNReal.one_lt_top)
  have e : (F.fib σ θ).real S = (∫⁻ B : Mat l 2, σ (F.join θ B) S).toReal :=
    congrArg ENNReal.toReal (ps_fib_apply hF θ hS)
  rw [e]
  exact h

private lemma ps_polyE (hF : IsFib F) {K : Set (Z 3 2)} {d b C₀ : ℝ} (hD : FiveData K σ d b C₀)
    {ε : ℝ} (hε : 0 < ε) : PolyExc fun i ↦ F.prob σ (evE F σ (5 + ε) i) := by
  obtain ⟨c, _, hc8, hc⟩ := prob_point (σ := σ) hF hD.test.chart
  obtain ⟨C, hC0, hC⟩ := ps_light hD
  refine ⟨ε, 8 * C, hε, fun i ↦ ?_⟩
  have hm : MeasurableSet {z : Z 3 2 | cm i (avg σ) z < (2 : ℝ) ^ (-(i : ℝ) * (5 + ε))} :=
    measurableSet_lt (ps_meas_cm i _) measurable_const
  have h1 := hc _ hm
  have h8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by simp
  have e : (2 : ℝ) ^ ((i : ℝ) * 5) * (2 : ℝ) ^ (-(i : ℝ) * (5 + ε)) = (2 : ℝ) ^ (-(i : ℝ) * ε) := by
    rw [ps_mul]
    congr 1
    ring
  calc F.prob σ (evE F σ (5 + ε) i)
      = c * avg σ {z : Z 3 2 | cm i (avg σ) z < (2 : ℝ) ^ (-(i : ℝ) * (5 + ε))} := h1
    _ ≤ 8 * ENNReal.ofReal (C * (2 : ℝ) ^ ((i : ℝ) * 5) * (2 : ℝ) ^ (-(i : ℝ) * (5 + ε))) :=
        mul_le_mul' hc8 (hC i _ (ps_pos _).le)
    _ = ENNReal.ofReal (8 * C * (2 : ℝ) ^ (-(i : ℝ) * ε)) := by
        rw [mul_assoc C, e, h8, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]

/-! ### Boxes -/

private lemma ps_me {k m : ℕ} (i : Fin m) (c : Fin k) : Measurable fun A : Mat k m ↦ A i c :=
  Matrix.measurable_apply

private lemma ps_box_meas (k m : ℕ) (b : ℝ) : MeasurableSet (box k m b) := by
  have e : box k m b = ⋂ i, ⋂ c, {A : Mat k m | |A i c| ≤ b} := by
    ext A
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [e]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun c ↦
    measurableSet_le (continuous_abs.measurable.comp (ps_me i c)) measurable_const

private lemma ps_volbox (k m : ℕ) (b : ℝ) : (volume : Measure (Mat k m)) (box k m b) < ∞ := by
  have hs : ({A | ∀ i c, |A i c| ≤ b} : Set (Fin m → Fin k → ℝ)) ⊆
      Metric.closedBall (0 : Fin m → Fin k → ℝ) |b| := by
    intro A hA
    have hA' : ∀ i c, |A i c| ≤ b := hA
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg b)).2 fun i ↦
      (pi_norm_le_iff_of_nonneg (abs_nonneg b)).2 fun c ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hA' i c).trans (le_abs_self b)
  have h : (volume : Measure (Fin m → Fin k → ℝ)) {A | ∀ i c, |A i c| ≤ b} < ∞ :=
    (measure_mono hs).trans_lt measure_closedBall_lt_top
  exact h

private lemma ps_volw (n : ℕ) : (volume : Measure (E n)) (wbox n) < ∞ := by
  have hs : wbox n ⊆ Metric.closedBall (0 : E n) ((n : ℝ) * 1) := by
    intro w hw
    have hw' : ∀ i, |w i| ≤ 1 := hw
    exact mem_closedBall_zero_iff.2 (ps_norm w zero_le_one hw')
  exact (measure_mono hs).trans_lt measure_closedBall_lt_top

private lemma ps_polyN (hF : IsFib F) (hσ : ∀ A, σ A univ ≤ 1)
    (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (S : Finset ((Fin l → ℤ) × (Fin 2 → ℤ))) {ε : ℝ}
    (hε : 0 < ε) : PolyExc fun i ↦ F.prob σ (evN F σ S ε i) := by
  obtain ⟨V, hVd⟩ : ∃ V : ℝ≥0∞, V = (volume : Measure (Mat j (l + 2))) (box j (l + 2) 4) := ⟨_, rfl⟩
  have hV : V ≠ ∞ := by
    rw [hVd]
    exact (ps_volbox j (l + 2) 4).ne
  refine ⟨ε, (S.card : ℝ) * 16 * 8 * V.toReal, hε, fun i ↦ ?_⟩
  have hbm := ps_box_meas j (l + 2) 4
  have hg : ∀ᵐ θ ∂F.dir, θ ∈ F.good := ae_iff.2 hF.dir_good
  have hind : Measurable ((box j (l + 2) 4).indicator fun _ ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator hbm
  have hpt : ∀ θ ∈ F.good, F.fib σ θ {z | evN F σ S ε i θ 0 z} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε)) * ((S.card : ℝ≥0∞) * 16) *
        (box j (l + 2) 4).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F.mat θ) := by
    intro θ hθ
    have := ps_fib_fin hF hσ h0 hθ
    by_cases hm : F.mat θ ∈ box j (l + 2) 4
    · rw [Set.indicator_of_mem hm, mul_one]
      have hq : Measurable (F.quo θ) := hF.quo_meas.comp measurable_prodMk_left
      have : IsFiniteMeasure (F.out σ θ) := Measure.isFiniteMeasure_map (F.fib σ θ) (F.quo θ)
      have hu : F.out σ θ univ ≤ 16 := by
        have e : F.out σ θ univ = F.fib σ θ univ := by
          show ((F.fib σ θ).map (F.quo θ)) univ = _
          rw [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ]
        rw [e]
        exact (fib_univ_le hF hσ h0 hθ).1
      have h1 : F.fib σ θ {z | evN F σ S ε i θ 0 z} ≤
          F.out σ θ {p | (2 : ℝ) ^ ((i : ℝ) * ε) * cm i (F.out σ θ) p <
            ∑ e ∈ S, cm i (F.out σ θ) (p + psCorner i e)} := by
        have h := Measure.le_map_apply (μ := F.fib σ θ) hq.aemeasurable
          {p | (2 : ℝ) ^ ((i : ℝ) * ε) * cm i (F.out σ θ) p <
            ∑ e ∈ S, cm i (F.out σ θ) (p + psCorner i e)}
        exact h
      have h2 := ps_markov (F.out σ θ) i S (ps_pos ((i : ℝ) * ε))
      have e2 : ((2 : ℝ) ^ ((i : ℝ) * ε))⁻¹ = (2 : ℝ) ^ (-(i : ℝ) * ε) := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_mul]
      rw [e2] at h2
      exact h1.trans (h2.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hu)))
    · rw [(fib_univ_le hF hσ h0 hθ).2 hm]
      simp
  have hmat : ∫⁻ θ, (box j (l + 2) 4).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F.mat θ) ∂F.dir ≤
      8 * V := by
    have h := hF.mat_le _ hind
    rw [lintegral_indicator_const hbm, one_mul, ← hVd] at h
    exact h
  calc F.prob σ (evN F σ S ε i)
      = ∫⁻ θ, F.fib σ θ {z | evN F σ S ε i θ 0 z} ∂F.dir :=
        prob_eq_fib (Ev := fun θ z ↦ evN F σ S ε i θ 0 z) hF hσ (ps_msN' hF hσ h0 S ε i)
    _ ≤ ∫⁻ θ, ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε)) * ((S.card : ℝ≥0∞) * 16) *
          (box j (l + 2) 4).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F.mat θ) ∂F.dir :=
        lintegral_mono_ae (hg.mono hpt)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε)) * ((S.card : ℝ≥0∞) * 16) *
          ∫⁻ θ, (box j (l + 2) 4).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F.mat θ) ∂F.dir :=
        lintegral_const_mul _ (hind.comp hF.mat_meas)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε)) * ((S.card : ℝ≥0∞) * 16) * (8 * V) :=
        mul_le_mul' le_rfl hmat
    _ = ENNReal.ofReal ((S.card : ℝ) * 16 * 8 * V.toReal * (2 : ℝ) ^ (-(i : ℝ) * ε)) := by
        have h16 : ENNReal.ofReal 16 = 16 := by simp
        have h8 : ENNReal.ofReal 8 = 8 := by simp
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hV, h16, h8]
        ring

private lemma ps_polyP (hF : IsFib F) {K : Set (Z 3 2)} {d b C₀ : ℝ} (hD : FiveData K σ d b C₀)
    (S : Finset ((Fin l → ℤ) × (Fin 2 → ℤ))) {ε : ℝ} (hε : 0 < ε) :
    PolyExc fun i ↦ F.prob σ (evP F σ S ε i) := by
  have hσ := hD.test.mass_le
  have := ps_avg_fin hD
  obtain ⟨W, hWd⟩ : ∃ W : ℝ≥0∞, W = F.prob σ (fun _ _ z ↦ z ∈ (univ : Set (Z 3 2))) := ⟨_, rfl⟩
  have hW : W ≠ ∞ := by
    obtain ⟨c, _, hc8, hc⟩ := prob_point (σ := σ) hF hD.test.chart
    rw [hWd, hc univ MeasurableSet.univ]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top (by norm_num) hc8) (measure_ne_top _ _)
  refine ⟨ε, (S.card : ℝ) * W.toReal, hε, fun i ↦ ?_⟩
  obtain ⟨M, hMd⟩ : ∃ M : ℝ≥0∞, M = ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * ε)) * (S.card : ℝ≥0∞) :=
    ⟨_, rfl⟩
  have hM : M ≠ ∞ := by
    rw [hMd]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  have hpt : ∀ θ B, σ (F.join θ B) {z | evP F σ S ε i θ B z} ≤
      M * σ (F.join θ B) {z | z ∈ (univ : Set (Z 3 2))} := by
    intro θ B
    have hq : Measurable (F.quo θ) := hF.quo_meas.comp measurable_prodMk_left
    have : IsFiniteMeasure (σ (F.join θ B)) := ⟨(hσ _).trans_lt ENNReal.one_lt_top⟩
    have : IsFiniteMeasure (F.psi σ θ B) :=
      Measure.isFiniteMeasure_map (σ (F.join θ B)) (F.quo θ)
    have hu : F.psi σ θ B univ = σ (F.join θ B) univ := by
      show ((σ (F.join θ B)).map (F.quo θ)) univ = _
      rw [Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ]
    have h1 := Measure.le_map_apply (μ := σ (F.join θ B)) hq.aemeasurable
      {p | (2 : ℝ) ^ ((i : ℝ) * ε) * cm i (F.psi σ θ B) p <
        ∑ e ∈ S, cm i (F.psi σ θ B) (p + psCorner i e)}
    have h2 := ps_markov (F.psi σ θ B) i S (ps_pos ((i : ℝ) * ε))
    have e2 : ((2 : ℝ) ^ ((i : ℝ) * ε))⁻¹ = (2 : ℝ) ^ (-(i : ℝ) * ε) := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_mul]
    rw [e2, hu, ← mul_assoc, ← hMd] at h2
    exact h1.trans h2
  calc F.prob σ (evP F σ S ε i)
      ≤ ∫⁻ θ, (∫⁻ B : Mat l 2, M * σ (F.join θ B) {z | z ∈ (univ : Set (Z 3 2))}) ∂F.dir :=
        lintegral_mono fun θ ↦ lintegral_mono fun B ↦ hpt θ B
    _ = M * W := by
        rw [hWd]
        refine Eq.trans (lintegral_congr fun θ ↦ lintegral_const_mul' _ _ hM) ?_
        exact lintegral_const_mul' _ _ hM
    _ = ENNReal.ofReal ((S.card : ℝ) * W.toReal * (2 : ℝ) ^ (-(i : ℝ) * ε)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hW, hMd]
        ring

end Events

private abbrev TF := (E 2 × E 2) × (E 1 × E 2)

/-! ### Changes of variables -/

section Change

variable {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}

private lemma ps_meas_sec {T : Type} [MeasurableSpace T] (hσ : ∀ A, σ A univ ≤ 1)
    {J : T → Mat 3 2} (hJ : Measurable J) {S : Set (T × Z 3 2)} (hS : MeasurableSet S) :
    Measurable fun t ↦ σ (J t) {z | (t, z) ∈ S} := by
  have : ProbabilityTheory.IsFiniteKernel σ := ⟨1, ENNReal.one_lt_top, hσ⟩
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := σ.comap J hJ) hS

private lemma ps_inner (g : E 1 × Mat 2 2 → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ θ : E 1 × E 2, (∫⁻ c : Mat 1 2, g (θ.1, joinA θ.1 θ.2 c))
        ∂(((volume : Measure (E 1)).restrict (wbox 1)).prod (volume : Measure (E 2))) =
      ∫⁻ q in wbox 1, ∫⁻ B : Mat 2 2, g (q, B) := by
  have hj : Measurable fun p : (E 1 × E 2) × Mat 1 2 ↦ (p.1.1, (joinA p.1.1 p.1.2 p.2 : Mat 2 2)) :=
    measurable_fst.fst.prodMk (measurable_joinA (l := 1) (m := 2))
  have hm : Measurable fun θ : E 1 × E 2 ↦ ∫⁻ c : Mat 1 2, g (θ.1, joinA θ.1 θ.2 c) :=
    Measurable.lintegral_prod_right'
      (f := fun p : (E 1 × E 2) × Mat 1 2 ↦ g (p.1.1, joinA p.1.1 p.1.2 p.2)) (hg.comp hj)
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun q ↦ ?_
  exact lintegral_joinA (l := 1) (m := 2) q (fun B ↦ g (q, B)) (hg.comp measurable_prodMk_left)

private lemma ps_flag_int (Ψ : (E 2 × E 2) × (E 1 × Mat 2 2) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ θ, (∫⁻ c : Mat 1 2, Ψ (θ.1, θ.2.1, joinA θ.2.1 θ.2.2 c)) ∂flagFib.dir =
      ∫⁻ θ : E 2 × E 2, (∫⁻ q in wbox 1, ∫⁻ B : Mat 2 2, Ψ (θ, q, B))
        ∂(((volume : Measure (E 2)).restrict (wbox 2)).prod (volume : Measure (E 2))) := by
  have hj : Measurable fun p : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
      (p.1.1, p.1.2.1, (joinA p.1.2.1 p.1.2.2 p.2 : Mat 2 2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      ((measurable_joinA (l := 1) (m := 2)).comp (measurable_fst.snd.prodMk measurable_snd)))
  have hm : Measurable fun θ : (E 2 × E 2) × (E 1 × E 2) ↦
      ∫⁻ c : Mat 1 2, Ψ (θ.1, θ.2.1, joinA θ.2.1 θ.2.2 c) :=
    Measurable.lintegral_prod_right'
      (f := fun p : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
        Ψ (p.1.1, p.1.2.1, joinA p.1.2.1 p.1.2.2 p.2)) (hΨ.comp hj)
  show ∫⁻ θ : (E 2 × E 2) × (E 1 × E 2),
      (∫⁻ c : Mat 1 2, Ψ (θ.1, θ.2.1, joinA θ.2.1 θ.2.2 c))
        ∂((((volume : Measure (E 2)).restrict (wbox 2)).prod (volume : Measure (E 2))).prod
          (((volume : Measure (E 1)).restrict (wbox 1)).prod (volume : Measure (E 2)))) = _
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun θ ↦ ?_
  exact ps_inner (fun p ↦ Ψ (θ, p)) (hΨ.comp measurable_prodMk_left)

end Change
section Count


variable {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)}

private lemma ps_change (Φ : Mat 3 2 × E 2 × E 1 → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ θ, (∫⁻ c : Mat 1 2, Φ (flagFib.join θ c, θ.1.1, θ.2.1)) ∂flagFib.dir ≤
      ∫⁻ A, ∫⁻ w, ∫⁻ q, Φ (A, w, q) := by
  have hJ := measurable_joinA (l := 2) (m := 2)
  have h1 := ps_flag_int (fun p ↦ Φ (joinA p.1.1 p.1.2 p.2.2, p.1.1, p.2.1))
    (hΦ.comp ((hJ.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk
      (measurable_fst.fst.prodMk measurable_snd.fst)))
  have a : Measurable fun p : (E 2 × E 2) × E 1 ↦
      ∫⁻ B : Mat 2 2, Φ (joinA p.1.1 p.1.2 B, p.1.1, p.2) :=
    Measurable.lintegral_prod_right'
      (f := fun p : ((E 2 × E 2) × E 1) × Mat 2 2 ↦ Φ (joinA p.1.1.1 p.1.1.2 p.2, p.1.1.1, p.1.2))
      (hΦ.comp ((hJ.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
        (measurable_fst.fst.fst.prodMk measurable_fst.snd)))
  have hm : Measurable fun θ : E 2 × E 2 ↦
      ∫⁻ q in wbox 1, ∫⁻ B : Mat 2 2, Φ (joinA θ.1 θ.2 B, θ.1, q) := a.lintegral_prod_right'
  have hq : Measurable fun p : Mat 3 2 × E 2 ↦ ∫⁻ q in wbox 1, Φ (p.1, p.2, q) :=
    Measurable.lintegral_prod_right' (f := fun p : (Mat 3 2 × E 2) × E 1 ↦ Φ (p.1.1, p.1.2, p.2))
      (hΦ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have h3 : ∀ w : E 2, ∫⁻ v : E 2, ∫⁻ q in wbox 1, ∫⁻ B : Mat 2 2, Φ (joinA w v B, w, q) =
      ∫⁻ A, ∫⁻ q in wbox 1, Φ (A, w, q) := by
    intro w
    refine Eq.trans (lintegral_congr fun v ↦ ?_)
      (lintegral_joinA (l := 2) (m := 2) w (fun A ↦ ∫⁻ q in wbox 1, Φ (A, w, q))
        (hq.comp (measurable_id.prodMk measurable_const)))
    have hj : Measurable fun p : E 1 × Mat 2 2 ↦ (joinA w v p.2, w, p.1) := by
      have h : Measurable fun p : E 1 × Mat 2 2 ↦ (((w, v), p.2) : (E 2 × E 2) × Mat 2 2) :=
        measurable_const.prodMk measurable_snd
      exact (hJ.comp h).prodMk (measurable_const.prodMk measurable_fst)
    have hu : Measurable (Function.uncurry fun (q : E 1) (B : Mat 2 2) ↦ Φ (joinA w v B, w, q)) :=
      hΦ.comp hj
    exact lintegral_lintegral_swap (μ := (volume : Measure (E 1)).restrict (wbox 1))
      (ν := (volume : Measure (Mat 2 2))) hu.aemeasurable
  refine (h1.trans ((lintegral_prod _ hm.aemeasurable).trans (lintegral_congr h3))).le.trans ?_
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
  have hs : Measurable (Function.uncurry fun (w : E 2) (A : Mat 3 2) ↦
      ∫⁻ q in wbox 1, Φ (A, w, q)) := hq.comp (measurable_snd.prodMk measurable_fst)
  refine (lintegral_lintegral_swap hs.aemeasurable).le.trans ?_
  exact lintegral_mono fun A ↦ lintegral_mono fun w ↦ lintegral_mono' Measure.restrict_le_self le_rfl

private def evL (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (c : ℝ) (i : ℕ) (θ : TF) (_B : Mat 1 2) (z : Z 3 2) : Prop :=
  (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (lineFib.fib σ θ.1) z

private lemma ps_msL (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (c : ℝ) (i : ℕ) :
    MeasurableSet {p : (TF × Mat 1 2) × Z 3 2 | evL σ c i p.1.1 p.1.2 p.2} := by
  have hp : Measurable fun p : (TF × Mat 1 2) × Z 3 2 ↦ (p.1.1.1, p.2) :=
    measurable_fst.fst.fst.prodMk measurable_snd
  have h := (measurable_cm_fib lineFib_isFib hσ h0 i).comp hp
  exact measurableSet_lt measurable_const h

private lemma ps_polyL (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) {c : ℝ}
    (h : PolyExc fun i ↦ lineFib.prob σ fun θ _ z ↦
      (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (lineFib.fib σ θ) z) :
    PolyExc fun i ↦ flagFib.prob σ (evL σ c i) := by
  obtain ⟨κ, C, hκ, h⟩ := h
  have hW := (ps_volw 1).ne
  refine ⟨κ, ((volume : Measure (E 1)) (wbox 1)).toReal * C, hκ, fun i ↦ ?_⟩
  obtain ⟨Ψ, hΨd⟩ : ∃ Ψ : (E 2 × E 2) × Mat 2 2 → ℝ≥0∞, Ψ = fun t ↦ σ (joinA t.1.1 t.1.2 t.2)
      {z | (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (lineFib.fib σ t.1) z} := ⟨_, rfl⟩
  have hΨ : Measurable Ψ := by
    have hS : MeasurableSet {p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 |
        (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (lineFib.fib σ p.1.1) p.2} := by
      have hp : Measurable fun p : ((E 2 × E 2) × Mat 2 2) × Z 3 2 ↦ (p.1.1, p.2) :=
        measurable_fst.fst.prodMk measurable_snd
      have h := (measurable_cm_fib lineFib_isFib hσ h0 i).comp hp
      exact measurableSet_lt measurable_const h
    rw [hΨd]
    exact ps_meas_sec hσ (measurable_joinA (l := 2) (m := 2)) hS
  have h1 := ps_flag_int (fun p ↦ Ψ (p.1, p.2.2))
    (hΨ.comp (measurable_fst.prodMk measurable_snd.snd))
  have h3 : flagFib.prob σ (evL σ c i) =
      (∫⁻ θ : E 2 × E 2, (∫⁻ B : Mat 2 2, Ψ (θ, B))
        ∂(((volume : Measure (E 2)).restrict (wbox 2)).prod (volume : Measure (E 2)))) *
          (volume : Measure (E 1)) (wbox 1) := by
    rw [← lintegral_mul_const _ hΨ.lintegral_prod_right']
    refine Eq.trans (by rw [hΨd]; rfl) (h1.trans (lintegral_congr fun θ ↦ ?_))
    have e : ∀ r : ℝ≥0∞, ∫⁻ _q : E 1 in wbox 1, r = r * (volume : Measure (E 1)) (wbox 1) :=
      fun r ↦ setLIntegral_const _ r
    exact e (∫⁻ B : Mat 2 2, Ψ (θ, B))
  have h4 := h i
  show flagFib.prob σ (evL σ c i) ≤ _
  rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hW, mul_comm, h3]
  refine mul_le_mul' (le_trans (le_of_eq ?_) h4) le_rfl
  rw [hΨd]
  rfl

private lemma ps_total (hσ : ∀ A, σ A univ ≤ 1) (i : ℕ) (s : Finset (ℕ × Z 3 2))
    (G : ℕ × Z 3 2 → Set (Mat 3 2 × E 2 × E 1)) (hG : ∀ u, MeasurableSet (G u)) :
    flagFib.prob σ (fun θ B z ↦ ∃ u ∈ s, cell i z = cell i u.2 ∧
        (flagFib.join θ B, θ.1.1, θ.2.1) ∈ G u) ≤
      ∑ u ∈ s, ∫⁻ A, ∫⁻ w, ∫⁻ q, (G u).indicator
        (fun p ↦ ENNReal.ofReal ((σ p.1).real (cube i (cell i u.2)))) (A, w, q) := by
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : ℕ × Z 3 2 → Mat 3 2 × E 2 × E 1 → ℝ≥0∞, Φ = fun u ↦ (G u).indicator
      (fun p ↦ ENNReal.ofReal ((σ p.1).real (cube i (cell i u.2)))) := ⟨_, rfl⟩
  have hΦ : ∀ u, Measurable (Φ u) := by
    intro u
    rw [hΦd]
    exact (((σ.measurable_coe (ps_meas_cube i (cell i u.2))).ennreal_toReal.ennreal_ofReal).comp
      measurable_fst).indicator (hG u)
  have hjm : Measurable fun p : TF × Mat 1 2 ↦ (flagFib.join p.1 p.2, p.1.1.1, p.1.2.1) :=
    flagFib_isFib.join_meas.prodMk (measurable_fst.fst.fst.prodMk measurable_fst.snd.fst)
  have hpt : ∀ (θ : TF) (B : Mat 1 2), σ (flagFib.join θ B) {z | ∃ u ∈ s, cell i z = cell i u.2 ∧
      (flagFib.join θ B, θ.1.1, θ.2.1) ∈ G u} ≤
        ∑ u ∈ s, Φ u (flagFib.join θ B, θ.1.1, θ.2.1) := by
    intro θ B
    have hs : {z | ∃ u ∈ s, cell i z = cell i u.2 ∧ (flagFib.join θ B, θ.1.1, θ.2.1) ∈ G u} ⊆
        ⋃ u ∈ s, {z : Z 3 2 | cell i z = cell i u.2 ∧
          (flagFib.join θ B, θ.1.1, θ.2.1) ∈ G u} := by
      intro z hz
      obtain ⟨u, hu, h1, h2⟩ := hz
      exact Set.mem_iUnion₂.2 ⟨u, hu, ⟨h1, h2⟩⟩
    refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun u _ ↦ ?_))
    by_cases hm : (flagFib.join θ B, θ.1.1, θ.2.1) ∈ G u
    · have e : Φ u (flagFib.join θ B, θ.1.1, θ.2.1) =
          σ (flagFib.join θ B) (cube i (cell i u.2)) := by
        rw [hΦd]
        refine (Set.indicator_of_mem hm _).trans (ofReal_measureReal ?_)
        exact (((measure_mono (subset_univ _)).trans (hσ _)).trans_lt ENNReal.one_lt_top).ne
      rw [e]
      refine measure_mono fun z hz ↦ ?_
      have h2 : cell i z = cell i u.2 ∧ (flagFib.join θ B, θ.1.1, θ.2.1) ∈ G u := hz
      exact h2.1
    · refine le_trans (le_of_eq (measure_mono_null (fun z hz ↦ ?_) measure_empty)) bot_le
      have h2 : cell i z = cell i u.2 ∧ (flagFib.join θ B, θ.1.1, θ.2.1) ∈ G u := hz
      exact absurd h2.2 hm
  refine (lintegral_mono fun θ ↦ (lintegral_mono fun B ↦ hpt θ B).trans (le_of_eq
    (lintegral_finsetSum s fun u _ ↦ ((hΦ u).comp hjm).comp measurable_prodMk_left))).trans ?_
  refine (lintegral_finsetSum s fun u _ ↦ ((hΦ u).comp hjm).lintegral_prod_right').le.trans ?_
  refine (Finset.sum_le_sum fun u _ ↦ ps_change (Φ u) (hΦ u)).trans (le_of_eq ?_)
  rw [hΦd]

private lemma ps_A {d a ε : ℝ} {i : ℕ} {θ : TF} {B : Mat 1 2} {z : Z 3 2}
    (h : ¬ evA flagFib σ d a ε i θ B z) :
    cm i (avg σ) z ^ (1 - (d + a - 6) / (2 * d)) * cm i (flagFib.out σ θ) (flagFib.quo θ z) ≤
      cm i (flagFib.fib σ θ) z * (2 : ℝ) ^ (-(i : ℝ) * (3 - ε)) := by
  have h1 := not_lt.1 h
  have e1 : d + a - 2 * (((1 : ℕ) : ℝ) + 2) = d + a - 6 := by push_cast; ring
  have e2 : ((1 : ℕ) : ℝ) + 2 - ε = 3 - ε := by push_cast; ring
  rw [e1, e2] at h1
  exact h1

private lemma ps_f {d a : ℝ} (hd : 49 / 10 ≤ d) (hd5 : d ≤ 5) (ha3 : a ≤ 3) (h6 : 6 < d + a) :
    (d + a - 6) / 10 ≤ (d + a - 6) / (2 * d) ∧ (d + a - 6) / (2 * d) ≤ 1 / 2 := by
  refine ⟨div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

/-! ### Coordinates of the quotients -/

private lemma ps_quot_c1 {l m : ℕ} (w : E l) (v : E m) (z : Z (l + 1) m) (j : Fin l) :
    (quot w v z).1 j = z.1 j.succ - z.1 0 * w j :=
  rfl

private lemma ps_quot_c2 {l m : ℕ} (w : E l) (v : E m) (z : Z (l + 1) m) (e : Fin m) :
    (quot w v z).2 e = z.2 e - z.1 0 * v e :=
  rfl

private lemma ps_quot_sub {l m : ℕ} (w : E l) (v : E m) (x y : Z (l + 1) m) :
    quot w v (x - y) = quot w v x - quot w v y := by
  have e1 : ∀ c, (x - y).1 c = x.1 c - y.1 c := fun _ ↦ rfl
  have e2 : ∀ c, (x - y).2 c = x.2 c - y.2 c := fun _ ↦ rfl
  refine Prod.ext ?_ ?_
  · ext j
    have h : (quot w v x - quot w v y).1 j = (quot w v x).1 j - (quot w v y).1 j := rfl
    rw [h, ps_quot_c1, ps_quot_c1, ps_quot_c1, e1, e1]
    ring
  · ext j
    have h : (quot w v x - quot w v y).2 j = (quot w v x).2 j - (quot w v y).2 j := rfl
    rw [h, ps_quot_c2, ps_quot_c2, ps_quot_c2, e1, e2]
    ring

private lemma ps_sub_mul_le {x y u t r : ℝ} (hx : |x| ≤ t) (hy : |y| ≤ t) (hu : |u| ≤ r) :
    |x - y * u| ≤ t + t * r := by
  have h1 : |x - y * u| ≤ |x| + |y * u| := by
    have := abs_add_le x (-(y * u))
    rwa [abs_neg, ← sub_eq_add_neg] at this
  have h2 : |y * u| ≤ t * r := by
    rw [abs_mul]
    exact mul_le_mul hy hu (abs_nonneg _) ((abs_nonneg _).trans hy)
  linarith

private lemma ps_quot_bd {l m : ℕ} {w : E l} {v : E m} {z : Z (l + 1) m} {t r : ℝ}
    (hw : w ∈ wbox l) (hv : ∀ e, |v e| ≤ r) (h1 : ∀ c, |z.1 c| ≤ t) (h2 : ∀ e, |z.2 e| ≤ t) :
    (∀ c, |(quot w v z).1 c| ≤ t + t * 1) ∧ ∀ e, |(quot w v z).2 e| ≤ t + t * r := by
  refine ⟨fun c ↦ ?_, fun e ↦ ?_⟩
  · rw [ps_quot_c1]
    exact ps_sub_mul_le (h1 _) (h1 _) (hw c)
  · rw [ps_quot_c2]
    exact ps_sub_mul_le (h2 _) (h1 _) (hv e)

private lemma ps_slope_bd {l m : ℕ} {A : Mat (l + 1) m} {w : E l} (hA : A ∈ box (l + 1) m 1)
    (hw : w ∈ wbox l) (e : Fin m) : |slope A w e| ≤ 1 + (l : ℝ) := by
  have h : slope A w e = A e 0 + ∑ j : Fin l, A e j.succ * w j := rfl
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add (hA e 0) ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  calc ∑ j : Fin l, |A e j.succ * w j| ≤ ∑ _j : Fin l, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact (mul_le_mul (hA e j.succ) (hw j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = l := by simp

private lemma ps_tailC {l m : ℕ} (w : E l) (v : E m) (B : Mat l m) : tailC (joinA w v B) = B := by
  ext i j
  rfl

private lemma ps_quo_sub (θ : TF) (x y : Z 3 2) :
    flagFib.quo θ (x - y) = flagFib.quo θ x - flagFib.quo θ y := by
  show quot θ.2.1 θ.2.2 (quot θ.1.1 θ.1.2 (x - y)) =
    quot θ.2.1 θ.2.2 (quot θ.1.1 θ.1.2 x) - quot θ.2.1 θ.2.2 (quot θ.1.1 θ.1.2 y)
  rw [ps_quot_sub, ps_quot_sub]

private lemma ps_quo_norm {θ : TF} {B : Mat 1 2} (hθ : θ ∈ flagFib.good)
    (hJ : flagFib.join θ B ∈ box 3 2 1) (u : Z 3 2) : ‖flagFib.quo θ u‖ ≤ 24 * ‖u‖ := by
  have hw : θ.1.1 ∈ wbox 2 := hθ.1
  have hq : θ.2.1 ∈ wbox 1 := hθ.2
  have hJ' : joinA θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 B) ∈ box 3 2 1 := hJ
  have hv : ∀ e, |θ.1.2 e| ≤ 3 := by
    intro e
    have h := ps_slope_bd hJ' hw e
    rw [slope_joinA] at h
    norm_num at h
    exact h
  have hT : joinA θ.2.1 θ.2.2 B ∈ box 2 2 1 := by
    intro e c
    have h := hJ' e c.succ
    have e1 := congrFun (congrFun (ps_tailC θ.1.1 θ.1.2 (joinA θ.2.1 θ.2.2 B)) e) c
    rw [← e1]
    exact h
  have hv' : ∀ e, |θ.2.2 e| ≤ 2 := by
    intro e
    have h := ps_slope_bd hT hq e
    rw [slope_joinA] at h
    norm_num at h
    exact h
  have hu := norm_nonneg u
  obtain ⟨a1, a2⟩ := ps_quot_bd (z := u) hw hv (ps_c1 u) (ps_c2 u)
  obtain ⟨b1, b2⟩ := ps_quot_bd (z := quot θ.1.1 θ.1.2 u) (t := 4 * ‖u‖) hq hv'
    (fun c ↦ (a1 c).trans (by linarith)) (fun c ↦ (a2 c).trans (by linarith))
  show ‖quot θ.2.1 θ.2.2 (quot θ.1.1 θ.1.2 u)‖ ≤ 24 * ‖u‖
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have h := ps_norm (quot θ.2.1 θ.2.2 (quot θ.1.1 θ.1.2 u)).1 (t := 8 * ‖u‖) (by positivity)
      (fun c ↦ (b1 c).trans (by linarith))
    norm_num at h
    linarith
  · have h := ps_norm (quot θ.2.1 θ.2.2 (quot θ.1.1 θ.1.2 u)).2 (t := 12 * ‖u‖) (by positivity)
      (fun c ↦ (b2 c).trans (by linarith))
    norm_num at h
    linarith

private lemma ps_quo_meas (θ : TF) : Measurable (flagFib.quo θ) :=
  flagFib_isFib.quo_meas.comp measurable_prodMk_left

/-! ### Sums over the cubes near a fibre -/

private lemma ps_near_sum {l : ℕ} (ν : Measure (Z 3 2)) [IsFiniteMeasure ν] (q : Z 3 2 → Z l 2)
    (hq : Measurable q) (i : ℕ) (X : Finset (Z 3 2))
    (hinj : ∀ x ∈ X, ∀ y ∈ X, cell i x = cell i y → x = y) (z : Z 3 2) (n : ℕ)
    (P : Z 3 2 → Prop) [DecidablePred P]
    (hP : ∀ y ∈ X, P y → ∀ z', cell i z' = cell i y → ‖q z' - q z‖ ≤ (n : ℝ) * (2 : ℝ)⁻¹ ^ i) :
    ∑ y ∈ X with P y, cm i ν y ≤
      ∑ e ∈ psIx l 2 (n + 1), cm i (ν.map q) (q z + psCorner i e) := by
  have h1 := ps_sum_le ν i (X.filter P)
    (fun x hx y hy ↦ hinj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1)
    (q ⁻¹' ⋃ e ∈ psIx l 2 (n + 1), cube i (cell i (q z + psCorner i e))) (by
      intro y hy z' hz'
      obtain ⟨hyX, hyP⟩ := Finset.mem_filter.1 hy
      obtain ⟨e, he, h⟩ := ps_adj (hP y hyX hyP z' hz')
      refine Set.mem_iUnion₂.2 ⟨e, he, ?_⟩
      exact h.trans (ps_cell_add i (q z) e).symm)
  have hm : MeasurableSet (⋃ e ∈ psIx l 2 (n + 1), cube i (cell i (q z + psCorner i e)) :
      Set (Z l 2)) := Finset.measurableSet_biUnion _ fun e _ ↦ ps_meas_cube i _
  rw [← map_measureReal_apply hq hm] at h1
  exact h1.trans (measureReal_biUnion_finset_le _ _)

private lemma ps_tube_ge {l : ℕ} {K : Set (Z 3 2)} (ν : Measure (Z 3 2)) [IsFiniteMeasure ν]
    (hK : ν Kᶜ = 0) (q : Z 3 2 → Z l 2) (hq : Measurable q) (i : ℕ) (X : Finset (Z 3 2))
    (z : Z 3 2) (P : Z 3 2 → Prop) [DecidablePred P]
    (hP : ∀ z' ∈ K, cell i (q z') = cell i (q z) → ∃ y ∈ X, P y ∧ cell i z' = cell i y) :
    cm i (ν.map q) (q z) ≤ ∑ y ∈ X with P y, cm i ν y := by
  have hs : q ⁻¹' cube i (cell i (q z)) ⊆ Kᶜ ∪ ⋃ y ∈ X.filter P, cube i (cell i y) := by
    intro z' hz'
    by_cases hk : z' ∈ K
    · obtain ⟨y, hyX, hyP, h⟩ := hP z' hk hz'
      exact Or.inr (Set.mem_iUnion₂.2 ⟨y, Finset.mem_filter.2 ⟨hyX, hyP⟩, h⟩)
    · exact Or.inl hk
  have h0 : ν.real Kᶜ = 0 := by
    rw [Measure.real, hK, ENNReal.toReal_zero]
  calc cm i (ν.map q) (q z) = ν.real (q ⁻¹' cube i (cell i (q z))) :=
        map_measureReal_apply hq (ps_meas_cube i _)
    _ ≤ ν.real (Kᶜ ∪ ⋃ y ∈ X.filter P, cube i (cell i y)) := measureReal_mono hs (measure_ne_top _ _)
    _ ≤ ν.real Kᶜ + ν.real (⋃ y ∈ X.filter P, cube i (cell i y)) := measureReal_union_le _ _
    _ ≤ 0 + ∑ y ∈ X with P y, cm i ν y :=
        add_le_add h0.le (measureReal_biUnion_finset_le _ _)
    _ = _ := zero_add _

/-! ### The centers -/

private lemma ps_corner_inj (i : ℕ) :
    Function.Injective (psCorner i : (Fin 3 → ℤ) × (Fin 2 → ℤ) → Z 3 2) := fun p q h ↦ by
  rw [← ps_cell_corner i p, ← ps_cell_corner i q, h]

/-- The corners of the cubes with index in `[-n, n]`. -/
private noncomputable def psX (i n : ℕ) : Finset (Z 3 2) :=
  (psIx 3 2 n).map ⟨psCorner i, ps_corner_inj i⟩

private lemma ps_X_mem {i n : ℕ} {x : Z 3 2} : x ∈ psX i n ↔ ∃ q ∈ psIx 3 2 n, psCorner i q = x :=
  Finset.mem_map

private lemma ps_X_inj {i n : ℕ} :
    ∀ x ∈ psX i n, ∀ y ∈ psX i n, cell i x = cell i y → x = y := by
  intro x hx y hy h
  obtain ⟨p, _, rfl⟩ := ps_X_mem.1 hx
  obtain ⟨q, _, rfl⟩ := ps_X_mem.1 hy
  rw [ps_cell_corner, ps_cell_corner] at h
  rw [h]

private lemma ps_X_norm {i n : ℕ} {N : ℝ} (hN : 0 ≤ N) (hn : (n : ℝ) = (2 : ℝ) ^ i * N) {x : Z 3 2}
    (hx : x ∈ psX i n) : ‖x‖ ≤ 3 * N := by
  obtain ⟨q, hq, rfl⟩ := ps_X_mem.1 hx
  obtain ⟨h1, h2⟩ := ps_mem_ix.1 hq
  have hp := ps_hpos i
  have c : ∀ m : ℤ, -(n : ℤ) ≤ m ∧ m ≤ n → |(2 : ℝ)⁻¹ ^ i * (m : ℝ)| ≤ N := by
    intro m hm
    have h3 : |(m : ℝ)| ≤ n := by
      rw [abs_le]
      exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
    rw [abs_mul, abs_of_pos hp]
    calc (2 : ℝ)⁻¹ ^ i * |(m : ℝ)| ≤ (2 : ℝ)⁻¹ ^ i * n := mul_le_mul_of_nonneg_left h3 hp.le
      _ = ((2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i) * N := by rw [hn]; ring
      _ = N := by rw [ps_pow, one_mul]
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have h := ps_norm (psCorner i q : Z 3 2).1 hN fun j ↦ c _ (h1 j)
    norm_num at h
    exact h
  · have h := ps_norm (psCorner i q : Z 3 2).2 hN fun j ↦ c _ (h2 j)
    norm_num at h
    linarith

private lemma ps_X_sep {i n : ℕ} {x y : Z 3 2} (hx : x ∈ psX i n) (hy : y ∈ psX i n) (hne : x ≠ y) :
    (2 : ℝ)⁻¹ ^ i ≤ ‖x - y‖ := by
  by_contra hcon
  have hlt := not_le.1 hcon
  obtain ⟨p, _, rfl⟩ := ps_X_mem.1 hx
  obtain ⟨q, _, rfl⟩ := ps_X_mem.1 hy
  have hp := ps_hpos i
  have c : ∀ m n : ℤ, |(2 : ℝ)⁻¹ ^ i * (m : ℝ) - (2 : ℝ)⁻¹ ^ i * (n : ℝ)| < (2 : ℝ)⁻¹ ^ i → m = n := by
    intro m n h
    rw [← mul_sub, abs_mul, abs_of_pos hp] at h
    have h1 : |(m : ℝ) - n| < 1 := by
      by_contra h2
      have := mul_le_mul_of_nonneg_left (not_lt.1 h2) hp.le
      linarith
    have h2 : |m - n| < 1 := by exact_mod_cast h1
    have h3 := Int.abs_lt_one_iff.1 h2
    omega
  apply hne
  congr 1
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · exact c _ _ ((ps_c1 (psCorner i p - psCorner i q : Z 3 2) j).trans_lt hlt)
  · exact c _ _ ((ps_c2 (psCorner i p - psCorner i q : Z 3 2) j).trans_lt hlt)

private lemma ps_near5 {i : ℕ} {y z : Z 3 2} (h : cell i y = cell i z) :
    ‖z - y‖ ≤ 5 * (2 : ℝ)⁻¹ ^ i := by
  have h1 := ps_near h
  norm_num at h1 ⊢
  exact h1

private lemma ps_cube_scale {K : Set (Z 3 2)} (hσ : TestFamily K 3.492 σ) {i n : ℕ} {N R ε : ℝ}
    (hi : 0 < i) (hN : 0 ≤ N) (hn : (n : ℝ) = (2 : ℝ) ^ i * N) (hR1 : 1 ≤ R) (hRN : 3 * N ≤ R)
    (hb : (6 : ℝ) ^ (3.492 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * ε) ≤ 1) :
    CubeScale ε R ((2 : ℝ)⁻¹ ^ i) (psX i n) (fun x A ↦ cm i (σ A) x) := by
  have hp := ps_hpos i
  have hfin : ∀ A, IsFiniteMeasure (σ A) := fun A ↦ ⟨(hσ.mass_le A).trans_lt ENNReal.one_lt_top⟩
  refine ⟨hp, pow_lt_one₀ (by norm_num) (by norm_num) hi.ne',
    fun x hx ↦ (ps_X_norm hN hn hx).trans hRN, fun x hx y hy hne ↦ ?_, fun x ↦ ?_,
    fun x A ↦ measureReal_nonneg, fun x A hA ↦ ?_, fun A ↦ ?_, fun x hx A ρ hρ _ ↦ ?_⟩
  · refine le_trans ?_ (ps_X_sep hx hy hne)
    exact mul_le_of_le_one_left hp.le (inv_le_one_of_one_le₀ hR1)
  · exact (σ.measurable_coe (ps_meas_cube i (cell i x))).ennreal_toReal
  · show (σ A).real _ = 0
    rw [hσ.chart A hA]
    simp
  · refine (ps_sum_le (σ A) i (psX i n) ps_X_inj univ fun _ _ ↦ subset_univ _).trans ?_
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hσ.mass_le A)
  · have hρ0 : 0 < ρ := hp.trans_le hρ
    have h1 := ps_sum_le (σ A) i ((psX i n).filter fun y ↦ ‖x - y‖ ≤ ρ)
      (fun x hx y hy ↦ ps_X_inj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1)
      (Metric.closedBall x (6 * ρ)) (by
        intro y hy z hz
        have h2 := (Finset.mem_filter.1 hy).2
        have h3 : ‖z - y‖ ≤ 5 * (2 : ℝ)⁻¹ ^ i := ps_near5 (Eq.symm hz)
        rw [mem_closedBall_iff_norm]
        have h4 : z - x = (z - y) - (x - y) := by abel
        rw [h4]
        refine (norm_sub_le _ _).trans ?_
        linarith)
    have h2 : (σ A).real (Metric.closedBall x (6 * ρ)) ≤ 1 * (6 * ρ) ^ (3.492 : ℝ) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hσ.frost A x (6 * ρ) (by positivity))
    have h3 : (6 : ℝ) ^ (3.492 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ i) ^ (-ε) := by
      rw [ps_h]
      have h4 := ps_absorb hb 0
      rw [mul_zero, Real.rpow_zero, mul_one, zero_sub] at h4
      exact h4
    refine h1.trans (h2.trans ?_)
    rw [one_mul, Real.mul_rpow (by norm_num) hρ0.le]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hρ0.le _)

/-! ### The projected tests -/

private lemma ps_PA_c {A : Mat 3 2} (z : Z 3 2) (e : Fin 2) :
    (PA A z) e = z.2 e - ∑ j, A e j * z.1 j :=
  rfl

private lemma ps_PA_sub (A : Mat 3 2) (x y : Z 3 2) : PA A (x - y) = PA A x - PA A y := by
  have e1 : ∀ c, (x - y).1 c = x.1 c - y.1 c := fun _ ↦ rfl
  have e2 : ∀ c, (x - y).2 c = x.2 c - y.2 c := fun _ ↦ rfl
  ext e
  have h : (PA A x - PA A y) e = PA A x e - PA A y e := rfl
  rw [h, ps_PA_c, ps_PA_c, ps_PA_c, e2]
  simp only [e1, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma ps_PA_norm {A : Mat 3 2} (hA : A ∈ box 3 2 1) (u : Z 3 2) : ‖PA A u‖ ≤ 8 * ‖u‖ := by
  have h1 : ∀ e, |(PA A u) e| ≤ 4 * ‖u‖ := by
    intro e
    rw [ps_PA_c]
    have h2 : |∑ j, A e j * u.1 j| ≤ 3 * ‖u‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin 3, |A e j * u.1 j| ≤ ∑ _j : Fin 3, ‖u‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            calc |A e j| * |u.1 j| ≤ 1 * ‖u‖ :=
                  mul_le_mul (hA e j) (ps_c1 u j) (abs_nonneg _) zero_le_one
              _ = ‖u‖ := one_mul _
        _ = 3 * ‖u‖ := by simp
    have h3 := abs_add_le (u.2 e) (-∑ j, A e j * u.1 j)
    rw [abs_neg, ← sub_eq_add_neg] at h3
    linarith [ps_c2 u e]
  have h := ps_norm (PA A u) (by positivity) h1
  norm_num at h
  linarith

private lemma ps_PA_meas (A : Mat 3 2) : Measurable (PA A) := by
  have h : Continuous (PA A) :=
    continuous_snd.sub ((LinearMap.continuous_of_finiteDimensional _).comp continuous_fst)
  exact h.measurable

private lemma ps_base {K : Set (Z 3 2)} {d b C₀ : ℝ} (hD : FiveData K σ d b C₀) {i n : ℕ}
    {R ε : ℝ} (hR : 0 ≤ R) (hs : |C₀| * (R + 40) ^ b * (2 : ℝ) ^ (-(i : ℝ) * ε) ≤ 1)
    (x : Z 3 2) (A : Mat 3 2) :
    (∑ y ∈ psX i n with ‖PA A (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i, cm i (σ A) y) ≤
      ((2 : ℝ)⁻¹ ^ i) ^ (b - ε) := by
  have hp := ps_hpos i
  by_cases hA : A ∈ box 3 2 1
  · have : IsFiniteMeasure (σ A) := ⟨(hD.test.mass_le A).trans_lt ENNReal.one_lt_top⟩
    have h1 := ps_sum_le (σ A) i ((psX i n).filter fun y ↦ ‖PA A (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i)
      (fun x hx y hy ↦ ps_X_inj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1)
      (PA A ⁻¹' Metric.closedBall (PA A x) ((R + 40) * (2 : ℝ)⁻¹ ^ i)) (by
        intro y hy z hz
        have h2 := (Finset.mem_filter.1 hy).2
        have h3 : ‖z - y‖ ≤ 5 * (2 : ℝ)⁻¹ ^ i := ps_near5 (Eq.symm hz)
        rw [Set.mem_preimage, mem_closedBall_iff_norm]
        have h4 : PA A z - PA A x = PA A (z - y) + PA A (y - x) := by
          rw [ps_PA_sub, ps_PA_sub]
          abel
        rw [h4]
        refine (norm_add_le _ _).trans ?_
        have h5 := ps_PA_norm hA (z - y)
        linarith)
    rw [← map_measureReal_apply (ps_PA_meas A) Metric.isClosed_closedBall.measurableSet] at h1
    have h2 : ((σ A).map (PA A)).real (Metric.closedBall (PA A x) ((R + 40) * (2 : ℝ)⁻¹ ^ i)) ≤
        |C₀| * ((R + 40) * (2 : ℝ)⁻¹ ^ i) ^ b := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((hD.base A (PA A x) _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    refine h1.trans (h2.trans ?_)
    rw [Real.mul_rpow (by positivity) hp.le, ps_h, ps_h, ← mul_assoc]
    exact ps_absorb hs b
  · have h1 : ∀ y, cm i (σ A) y = 0 := by
      intro y
      show (σ A).real _ = 0
      rw [hD.test.chart A hA]
      simp
    simp only [h1, Finset.sum_const_zero]
    positivity

/-! ### The selected matrices and directions -/

private lemma ps_slope_meas {l m : ℕ} :
    Measurable fun p : Mat (l + 1) m × E l ↦ slope p.1 p.2 := by
  have h : Measurable fun (p : Mat (l + 1) m × E l) (e : Fin m) ↦
      p.1 e 0 + ∑ j : Fin l, p.1 e j.succ * p.2 j :=
    measurable_pi_iff.2 fun e ↦ ((ps_me e 0).comp measurable_fst).add
      (Finset.measurable_fun_sum _ fun j _ ↦
        ((ps_me e j.succ).comp measurable_fst).mul ((ps_mc j).comp measurable_snd))
  exact (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp h

private lemma ps_tail_meas {l m : ℕ} : Measurable (tailC : Mat (l + 1) m → Mat l m) := by
  have h : Measurable fun (A : Mat (l + 1) m) (e : Fin m) (c : Fin l) ↦ A e c.succ :=
    measurable_pi_iff.2 fun e ↦ measurable_pi_iff.2 fun c ↦ ps_me e c.succ
  exact h

/-- The plane in the graph of `A` over the directions `(1, w)` and `(0, 1, q)`. -/
private noncomputable def psT (p : Mat 3 2 × E 2 × E 1) : TF :=
  ((p.2.1, slope p.1 p.2.1), (p.2.2, slope (tailC p.1) p.2.2))

private lemma ps_T_meas : Measurable psT := by
  have h1 : Measurable fun p : Mat 3 2 × E 2 × E 1 ↦ slope p.1 p.2.1 :=
    ps_slope_meas.comp (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable fun p : Mat 3 2 × E 2 × E 1 ↦ slope (tailC p.1) p.2.2 :=
    ps_slope_meas.comp ((ps_tail_meas.comp measurable_fst).prodMk measurable_snd.snd)
  exact (measurable_snd.fst.prodMk h1).prodMk (measurable_snd.snd.prodMk h2)

private lemma ps_T_join (θ : TF) (B : Mat 1 2) : psT (flagFib.join θ B, θ.1.1, θ.2.1) = θ := by
  have h1 : slope (flagFib.join θ B) θ.1.1 = θ.1.2 := slope_joinA _ _ _
  have h2 : tailC (flagFib.join θ B) = joinA θ.2.1 θ.2.2 B := ps_tailC _ _ _
  have h3 : slope (tailC (flagFib.join θ B)) θ.2.1 = θ.2.2 := by
    rw [h2]
    exact slope_joinA _ _ _
  show ((θ.1.1, slope (flagFib.join θ B) θ.1.1),
    (θ.2.1, slope (tailC (flagFib.join θ B)) θ.2.1)) = θ
  rw [h1, h3]

/-- The conditions on a plane and a matrix at `x`. -/
private def psQ (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) (X : Finset (Z 3 2))
    (a C l c₁ ε R : ℝ) (x : Z 3 2) (θ : TF) (A : Mat 3 2) : Prop :=
  (θ.1.1 ∈ wbox 2 ∧ θ.2.1 ∈ wbox 1) ∧
    cm i (lineFib.fib σ θ.1) x ≤ ((2 : ℝ)⁻¹ ^ i) ^ (c₁ - ε) ∧
    ((2 : ℝ)⁻¹ ^ i) ^ (C + ε) ≤ cm i (flagFib.fib σ θ) x ∧
    (∑ y ∈ X with ‖flagFib.quo θ (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i, cm i (flagFib.fib σ θ) y) ≤
      ((2 : ℝ)⁻¹ ^ i) ^ (a - ε) ∧
    ((2 : ℝ)⁻¹ ^ i) ^ (3.492 - l + ε) ≤
      ∑ y ∈ X with ‖flagFib.quo θ (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i, cm i (σ A) y ∧
    (∑ y ∈ X with ‖flagFib.quo θ (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i, cm i (σ A) y) ≤
      ((2 : ℝ)⁻¹ ^ i) ^ (3.492 - l - ε)

private def psG (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) (i : ℕ) (X : Finset (Z 3 2))
    (a C l c₁ ε R : ℝ) (x : Z 3 2) : Set (Mat 3 2 × E 2 × E 1) :=
  {p | psQ σ i X a C l c₁ ε R x (psT p) p.1}

private lemma ps_wbox_meas (n : ℕ) : MeasurableSet (wbox n) := by
  have e : wbox n = ⋂ j, {w : E n | |w j| ≤ 1} := by
    ext w
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [e]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_le (continuous_abs.measurable.comp (ps_mc j)) measurable_const

private lemma ps_G_meas (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0) (i : ℕ)
    (X : Finset (Z 3 2)) (a C l c₁ ε R : ℝ) (x : Z 3 2) :
    MeasurableSet (psG σ i X a C l c₁ ε R x) := by
  have hT := ps_T_meas
  have m1 : Measurable fun p ↦ cm i (lineFib.fib σ (psT p).1) x := by
    have hp : Measurable fun p ↦ ((psT p).1, x) := hT.fst.prodMk measurable_const
    have h := (measurable_cm_fib lineFib_isFib hσ h0 i).comp hp
    exact h
  have m2 : ∀ y, Measurable fun p ↦ cm i (flagFib.fib σ (psT p)) y := by
    intro y
    have hp : Measurable fun p ↦ (psT p, y) := hT.prodMk measurable_const
    have h := (measurable_cm_fib flagFib_isFib hσ h0 i).comp hp
    exact h
  have m3 : ∀ y, Measurable fun p : Mat 3 2 × E 2 × E 1 ↦ cm i (σ p.1) y := by
    intro y
    have h := (σ.measurable_coe (ps_meas_cube i (cell i y))).ennreal_toReal.comp
      (measurable_fst : Measurable fun p : Mat 3 2 × E 2 × E 1 ↦ p.1)
    exact h
  have m4 : ∀ y, MeasurableSet {p | ‖flagFib.quo (psT p) (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i} := by
    intro y
    have hp : Measurable fun p ↦ (psT p, y - x) := hT.prodMk measurable_const
    have h := flagFib_isFib.quo_meas.comp hp
    exact measurableSet_le h.norm measurable_const
  have s : ∀ g : Z 3 2 → Mat 3 2 × E 2 × E 1 → ℝ, (∀ y, Measurable (g y)) →
      Measurable fun p ↦ ∑ y ∈ X with ‖flagFib.quo (psT p) (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i, g y p := by
    intro g hg
    simp only [Finset.sum_filter]
    exact Finset.measurable_fun_sum _ fun y _ ↦ Measurable.ite (m4 y) (hg y) measurable_const
  have t1 : MeasurableSet {p : Mat 3 2 × E 2 × E 1 | (psT p).1.1 ∈ wbox 2} :=
    hT.fst.fst (ps_wbox_meas 2)
  have t2 : MeasurableSet {p : Mat 3 2 × E 2 × E 1 | (psT p).2.1 ∈ wbox 1} :=
    hT.snd.fst (ps_wbox_meas 1)
  have s2 := s _ m2
  have s3 := s _ m3
  exact (t1.inter t2).inter ((measurableSet_le m1 measurable_const).inter
    ((measurableSet_le measurable_const (m2 x)).inter ((measurableSet_le s2 measurable_const).inter
      ((measurableSet_le measurable_const s3).inter (measurableSet_le s3 measurable_const)))))

private lemma ps_fib1 (hσ : ∀ A, σ A univ ≤ 1) (i : ℕ) (x : Z 3 2) (w v : E 2) :
    fib1 (fun A ↦ cm i (σ A) x) w v = cm i (lineFib.fib σ (w, v)) x :=
  ps_fib_real lineFib_isFib hσ (w, v) (ps_meas_cube i (cell i x))

private lemma ps_fib2 (hσ : ∀ A, σ A univ ≤ 1) (i : ℕ) (x : Z 3 2) (w v : E 2) (q : E 1) (v' : E 2) :
    fib2 (fun A ↦ cm i (σ A) x) w v q v' = cm i (flagFib.fib σ ((w, v), (q, v'))) x :=
  ps_fib_real flagFib_isFib hσ ((w, v), (q, v')) (ps_meas_cube i (cell i x))

private lemma ps_plane (hσ : ∀ A, σ A univ ≤ 1) (h0 : ∀ A, A ∉ box 3 2 1 → σ A = 0)
    {a b C l c₁ ε η R : ℝ} {i : ℕ} {X : Finset (Z 3 2)}
    (hcs : CubeScale ε R ((2 : ℝ)⁻¹ ^ i) X (fun x A ↦ cm i (σ A) x))
    (hbase : ∀ x A, (∑ y ∈ X with ‖PA A (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i, cm i (σ A) y) ≤
      ((2 : ℝ)⁻¹ ^ i) ^ (b - ε))
    (hmass : ENNReal.ofReal (((2 : ℝ)⁻¹ ^ i) ^ η) ≤ ∑ x ∈ X, ∫⁻ A, ∫⁻ w, ∫⁻ q,
      (psG σ i X a C l c₁ ε R x).indicator (fun p ↦ ENNReal.ofReal (cm i (σ p.1) x)) (A, w, q)) :
    PlaneScale b a C l c₁ ε η R ((2 : ℝ)⁻¹ ^ i) X (fun x A ↦ cm i (σ A) x)
      (psG σ i X a C l c₁ ε R) := by
  refine
    { toCubeScale := hcs
      base_le := fun x _ A ↦ hbase x A
      good_meas := fun x _ ↦ ps_G_meas hσ h0 i X a C l c₁ ε R x
      good_dir := fun x _ p hp ↦ ?_
      good_line := fun x _ p hp ↦ ?_
      good_fib := fun x _ p hp ↦ ?_
      good_base := fun x _ p hp ↦ ?_
      good_tube := fun x _ p hp ↦ ?_
      good_tube_le := fun x _ p hp ↦ ?_
      good_mass := hmass }
  all_goals
    have hq : psQ σ i X a C l c₁ ε R x (psT p) p.1 := hp
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
  · exact q1
  · rw [ps_fib1 hσ]
    exact q2
  · rw [ps_fib2 hσ]
    exact q3
  · refine (Finset.sum_congr rfl fun y _ ↦ ps_fib2 hσ i y _ _ _ _).le.trans ?_
    exact q4
  · exact q5
  · exact q6

/-! ### A point off the exceptions is selected -/

private lemma ps_geo {θ : TF} {B : Mat 1 2} (hθ : θ ∈ flagFib.good)
    (hJ : flagFib.join θ B ∈ box 3 2 1) {i n₁ : ℕ} {R : ℝ} (hn₁ : R + 240 ≤ n₁) {x y z z' : Z 3 2}
    (hx : cell i x = cell i z) (hy : ‖flagFib.quo θ (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i)
    (hz' : cell i z' = cell i y) :
    ‖flagFib.quo θ z' - flagFib.quo θ z‖ ≤ (n₁ : ℝ) * (2 : ℝ)⁻¹ ^ i := by
  have hp := ps_hpos i
  have e : flagFib.quo θ z' - flagFib.quo θ z =
      flagFib.quo θ (z' - y) + flagFib.quo θ (y - x) - flagFib.quo θ (z - x) := by
    rw [ps_quo_sub, ps_quo_sub, ps_quo_sub]
    abel
  have h1 := (ps_quo_norm hθ hJ (z' - y)).trans (mul_le_mul_of_nonneg_left (ps_near5 hz'.symm)
    (by norm_num : (0 : ℝ) ≤ 24))
  have h2 := (ps_quo_norm hθ hJ (z - x)).trans (mul_le_mul_of_nonneg_left (ps_near5 hx)
    (by norm_num : (0 : ℝ) ≤ 24))
  have h3 := mul_le_mul_of_nonneg_right hn₁ hp.le
  rw [e]
  have h4 := norm_sub_le (flagFib.quo θ (z' - y) + flagFib.quo θ (y - x)) (flagFib.quo θ (z - x))
  have h5 := norm_add_le (flagFib.quo θ (z' - y)) (flagFib.quo θ (y - x))
  linarith

private lemma ps_near_le (ν : Measure (Z 3 2)) [IsFiniteMeasure ν] {θ : TF} {B : Mat 1 2}
    (hθ : θ ∈ flagFib.good) (hJ : flagFib.join θ B ∈ box 3 2 1) {i n n₁ : ℕ} {R p ε : ℝ}
    (hn₁ : R + 240 ≤ n₁) {x z : Z 3 2} (hx : cell i x = cell i z)
    (h1 : ∑ e ∈ psIx 1 2 (n₁ + 1), cm i (ν.map (flagFib.quo θ)) (flagFib.quo θ z + psCorner i e) ≤
      (2 : ℝ) ^ ((i : ℝ) * ε) * cm i (ν.map (flagFib.quo θ)) (flagFib.quo θ z))
    (h2 : cm i (ν.map (flagFib.quo θ)) (flagFib.quo θ z) ≤ (2 : ℝ) ^ (-(i : ℝ) * p)) :
    (∑ y ∈ psX i n with ‖flagFib.quo θ (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i, cm i ν y) ≤
      (2 : ℝ) ^ (-(i : ℝ) * (p - ε)) := by
  have h := ps_near_sum ν (flagFib.quo θ) (ps_quo_meas θ) i (psX i n) ps_X_inj z n₁
    (fun y ↦ ‖flagFib.quo θ (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i)
    (fun y _ hy z' hz' ↦ ps_geo hθ hJ hn₁ hx hy hz')
  refine h.trans (h1.trans ((mul_le_mul_of_nonneg_left h2 (ps_pos _).le).trans (le_of_eq ?_)))
  rw [ps_mul]
  congr 1
  ring

private lemma ps_near_ge {K : Set (Z 3 2)} (ν : Measure (Z 3 2)) [IsFiniteMeasure ν]
    (hK : ν Kᶜ = 0) {θ : TF} {B : Mat 1 2} (hθ : θ ∈ flagFib.good)
    (hJ : flagFib.join θ B ∈ box 3 2 1) {i n : ℕ} {N R : ℝ} (hn : (n : ℝ) = (2 : ℝ) ^ i * N)
    (hN : ∀ z ∈ K, ‖z‖ ≤ N) (hR : 243 ≤ R) {x z : Z 3 2} (hx : cell i x = cell i z) :
    cm i (ν.map (flagFib.quo θ)) (flagFib.quo θ z) ≤
      ∑ y ∈ psX i n with ‖flagFib.quo θ (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i, cm i ν y := by
  have hp := ps_hpos i
  refine ps_tube_ge ν hK (flagFib.quo θ) (ps_quo_meas θ) i (psX i n) z
    (fun y ↦ ‖flagFib.quo θ (y - x)‖ ≤ R * (2 : ℝ)⁻¹ ^ i) fun z' hz' hq ↦ ?_
  have hc : cell i (psCorner i (cell i z') : Z 3 2) = cell i z' := ps_cell_corner i _
  refine ⟨psCorner i (cell i z'), ps_X_mem.2 ⟨_, ps_ix_cell hn (hN z' hz'), rfl⟩, ?_, hc.symm⟩
  obtain ⟨y, hy⟩ : ∃ y : Z 3 2, y = psCorner i (cell i z') := ⟨_, rfl⟩
  rw [← hy] at hc ⊢
  have e : flagFib.quo θ (y - x) = (flagFib.quo θ z' - flagFib.quo θ z) +
      flagFib.quo θ (z - x) - flagFib.quo θ (z' - y) := by
    rw [ps_quo_sub, ps_quo_sub, ps_quo_sub]
    abel
  have h1 := (ps_quo_norm hθ hJ (z' - y)).trans (mul_le_mul_of_nonneg_left (ps_near5 hc)
    (by norm_num : (0 : ℝ) ≤ 24))
  have h2 := (ps_quo_norm hθ hJ (z - x)).trans (mul_le_mul_of_nonneg_left (ps_near5 hx)
    (by norm_num : (0 : ℝ) ≤ 24))
  have h3 : ‖flagFib.quo θ z' - flagFib.quo θ z‖ ≤ 3 * (2 : ℝ)⁻¹ ^ i := by
    have h := ps_near (y := flagFib.quo θ z) (z := flagFib.quo θ z') hq.symm
    norm_num at h ⊢
    exact h
  have h4 := norm_sub_le (flagFib.quo θ z' - flagFib.quo θ z + flagFib.quo θ (z - x))
    (flagFib.quo θ (z' - y))
  have h5 := norm_add_le (flagFib.quo θ z' - flagFib.quo θ z) (flagFib.quo θ (z - x))
  have h6 := mul_le_mul_of_nonneg_right hR hp.le
  rw [e]
  linarith

private lemma ps_sel {K : Set (Z 3 2)} {d b C₀ : ℝ} (hD : FiveData K σ d b C₀) {i n n₁ k : ℕ}
    {N R a C c₁ ε : ℝ} (hε : 0 < ε) (hn : (n : ℝ) = (2 : ℝ) ^ i * N) (hN : ∀ z ∈ K, ‖z‖ ≤ N)
    (hR : 243 ≤ R) (hn₁ : R + 240 ≤ n₁) {θ : TF} {B : Mat 1 2} {z x : Z 3 2}
    (hθ : θ ∈ flagFib.good) (hJ : flagFib.join θ B ∈ box 3 2 1) (hx : cell i x = cell i z)
    (nC : ¬ evC flagFib σ (a - ε / 10) i θ B z)
    (nN : ¬ evN flagFib σ (psIx 1 2 (n₁ + 1)) (ε / 10) i θ B z)
    (nP : ¬ evP flagFib σ (psIx 1 2 (n₁ + 1)) (ε / 10) i θ B z)
    (nL : ¬ evL σ (c₁ - ε / 10) i θ B z)
    (hC : (2 : ℝ) ^ (-(i : ℝ) * C) ≤ cm i (flagFib.fib σ θ) z)
    (hk1 : (2 : ℝ) ^ (-(i : ℝ) * ((k : ℝ) * (ε / 10) + ε / 10)) ≤
      cm i (flagFib.psi σ θ B) (flagFib.quo θ z))
    (hk2 : cm i (flagFib.psi σ θ B) (flagFib.quo θ z) ≤
      (2 : ℝ) ^ (-(i : ℝ) * ((k : ℝ) * (ε / 10) - ε / 10))) :
    (flagFib.join θ B, θ.1.1, θ.2.1) ∈
      psG σ i (psX i n) a C (3.492 - (k : ℝ) * (ε / 10)) c₁ ε R x := by
  have hσ := hD.test.mass_le
  have h0 := hD.test.chart
  have f1 : IsFiniteMeasure (flagFib.fib σ θ) := ps_fib_fin flagFib_isFib hσ h0 hθ
  have f2 : IsFiniteMeasure (σ (flagFib.join θ B)) := ⟨(hσ _).trans_lt ENNReal.one_lt_top⟩
  have hcm : ∀ ν : Measure (Z 3 2), cm i ν x = cm i ν z := by
    intro ν
    unfold cm
    rw [hx]
  have g1 := ps_near_le (n := n) (flagFib.fib σ θ) hθ hJ hn₁ hx (not_lt.1 nN) (not_lt.1 nC)
  have g2 := ps_near_le (n := n) (σ (flagFib.join θ B)) hθ hJ hn₁ hx (not_lt.1 nP) hk2
  have g3 := ps_near_ge (σ (flagFib.join θ B)) (ps_compl hD _) hθ hJ hn hN hR hx
  show psQ σ i (psX i n) a C (3.492 - (k : ℝ) * (ε / 10)) c₁ ε R x
    (psT (flagFib.join θ B, θ.1.1, θ.2.1)) (flagFib.join θ B)
  rw [ps_T_join]
  refine ⟨hθ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcm, ps_h]
    exact (not_lt.1 nL).trans (ps_le i (by linarith))
  · rw [hcm, ps_h]
    exact (ps_le i (by linarith)).trans hC
  · rw [ps_h]
    exact g1.trans (ps_le i (by linarith))
  · rw [ps_h]
    exact ((ps_le i (by linarith)).trans hk1).trans g3
  · rw [ps_h]
    exact g2.trans (ps_le i (by linarith))

private lemma ps_psi_le (hσ : ∀ A, σ A univ ≤ 1) (θ : TF) (B : Mat 1 2) (i : ℕ) (p : Z 1 2) :
    cm i (flagFib.psi σ θ B) p ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  show ((σ (flagFib.join θ B)).map (flagFib.quo θ)) (cube i (cell i p)) ≤ ENNReal.ofReal 1
  rw [Measure.map_apply (ps_quo_meas θ) (ps_meas_cube i _), ENNReal.ofReal_one]
  exact (measure_mono (subset_univ _)).trans (hσ _)

/-- The number of bins for the mass of the tube, times the width. -/
private noncomputable def psM (a b ε : ℝ) : ℕ :=
  ⌊(a + ε / 10 - ((a + b - 4) / b - ε / 10)) / (ε / 10)⌋₊ + 1

private noncomputable def psC (d a ε : ℝ) : ℝ :=
  (5 + ε / 10) * (1 - (d + a - 6) / (2 * d)) + (a + ε / 10) - (3 - ε / 10)

private lemma ps_incl {K : Set (Z 3 2)} {d b C₀ : ℝ} (hD : FiveData K σ d b C₀) {i n n₁ : ℕ}
    {N R a c₁ ε : ℝ} (hi : 0 < i) (hε : 0 < ε) (hg : (d + a - 6) / (2 * d) ≤ 1)
    (hn : (n : ℝ) = (2 : ℝ) ^ i * N) (hN : ∀ z ∈ K, ‖z‖ ≤ N) (hR : 243 ≤ R) (hn₁ : R + 240 ≤ n₁)
    {θ : TF} {B : Mat 1 2} {z : Z 3 2} (h : evC flagFib σ (a + ε / 10) i θ B z)
    (hθ : θ ∈ flagFib.good) (hJ : flagFib.join θ B ∈ box 3 2 1) (hz : z ∈ K) :
    evA flagFib σ d a (ε / 10) i θ B z ∨ evB flagFib σ a b (ε / 10) i θ B z ∨
      evC flagFib σ (a - ε / 10) i θ B z ∨ evE flagFib σ (5 + ε / 10) i θ B z ∨
      evN flagFib σ (psIx 1 2 (n₁ + 1)) (ε / 10) i θ B z ∨
      evP flagFib σ (psIx 1 2 (n₁ + 1)) (ε / 10) i θ B z ∨ evL σ (c₁ - ε / 10) i θ B z ∨
      ∃ u ∈ Finset.range (psM a b ε) ×ˢ psX i n, cell i z = cell i u.2 ∧
        (flagFib.join θ B, θ.1.1, θ.2.1) ∈
          psG σ i (psX i n) a (psC d a ε) (3.492 - (u.1 : ℝ) * (ε / 10)) c₁ ε R u.2 := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨nA, nB, nC, nE, nN, nP, nL, hne⟩ := hcon
  have hC' : (2 : ℝ) ^ (-(i : ℝ) * (a + ε / 10)) ≤ cm i (flagFib.out σ θ) (flagFib.quo θ z) :=
    le_of_lt h
  have uE : (2 : ℝ) ^ (-(i : ℝ) * (5 + ε / 10)) ≤ cm i (avg σ) z := not_lt.1 nE
  have low := ps_lower (by linarith) (ps_A nA) uE hC'
  have uB : cm i (flagFib.out σ θ) (flagFib.quo θ z) ≤ cm i (flagFib.psi σ θ B) (flagFib.quo θ z) *
      (2 : ℝ) ^ (-(i : ℝ) * ((a + b - 4) / b - ε / 10)) := not_lt.1 nB
  have t1 : (2 : ℝ) ^ (-(i : ℝ) * (a + ε / 10 - ((a + b - 4) / b - ε / 10))) ≤
      cm i (flagFib.psi σ θ B) (flagFib.quo θ z) := by
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (hC'.trans uB)) (ps_pos _)
    rw [ps_mul]
    congr 1
    ring
  obtain ⟨k, hk, hk1, hk2⟩ := ps_bin hi (by linarith : 0 < ε / 10) t1 (ps_psi_le hD.test.mass_le θ B i _)
  have hc : cell i (psCorner i (cell i z) : Z 3 2) = cell i z := ps_cell_corner i _
  refine hne ⟨(k, psCorner i (cell i z)), Finset.mem_product.2 ⟨hk,
    ps_X_mem.2 ⟨_, ps_ix_cell hn (hN z hz), rfl⟩⟩, hc.symm, ?_⟩
  exact ps_sel hD hε hn hN hR hn₁ hθ hJ hc nC nN nP nL low hk1 hk2

private lemma ps_prob_le {K : Set (Z 3 2)} {d b C₀ : ℝ} (hD : FiveData K σ d b C₀) {i n n₁ : ℕ}
    {N R a c₁ ε : ℝ} (hi : 0 < i) (hε : 0 < ε) (hg : (d + a - 6) / (2 * d) ≤ 1)
    (hn : (n : ℝ) = (2 : ℝ) ^ i * N) (hN : ∀ z ∈ K, ‖z‖ ≤ N) (hR : 243 ≤ R) (hn₁ : R + 240 ≤ n₁) :
    flagFib.prob σ (evC flagFib σ (a + ε / 10) i) ≤
      (flagFib.prob σ (evA flagFib σ d a (ε / 10) i) +
        (flagFib.prob σ (evB flagFib σ a b (ε / 10) i) +
          (flagFib.prob σ (evC flagFib σ (a - ε / 10) i) +
            (flagFib.prob σ (evE flagFib σ (5 + ε / 10) i) +
              (flagFib.prob σ (evN flagFib σ (psIx 1 2 (n₁ + 1)) (ε / 10) i) +
                (flagFib.prob σ (evP flagFib σ (psIx 1 2 (n₁ + 1)) (ε / 10) i) +
                  flagFib.prob σ (evL σ (c₁ - ε / 10) i))))))) +
      ∑ k ∈ Finset.range (psM a b ε), ∑ x ∈ psX i n, ∫⁻ A, ∫⁻ w, ∫⁻ q,
        (psG σ i (psX i n) a (psC d a ε) (3.492 - (k : ℝ) * (ε / 10)) c₁ ε R x).indicator
          (fun p ↦ ENNReal.ofReal (cm i (σ p.1) x)) (A, w, q) := by
  have hF := flagFib_isFib
  have hσ := hD.test.mass_le
  have h0 := hD.test.chart
  have t := ps_total hσ i (Finset.range (psM a b ε) ×ˢ psX i n)
    (fun u ↦ psG σ i (psX i n) a (psC d a ε) (3.492 - (u.1 : ℝ) * (ε / 10)) c₁ ε R u.2)
    (fun u ↦ ps_G_meas hσ h0 i _ _ _ _ _ _ _ _)
  rw [Finset.sum_product] at t
  have h1 := (ps_nice hF (ps_compl hD) h0 (evC flagFib σ (a + ε / 10) i)).trans
    (prob_mono fun θ B z h ↦ ps_incl (c₁ := c₁) hD hi hε hg hn hN hR hn₁ h.1 h.2.1 h.2.2.1 h.2.2.2)
  refine h1.trans ?_
  simp only [add_assoc]
  refine (prob_or hF hσ (ps_msA hF hσ h0 d a (ε / 10) i)).trans (add_le_add le_rfl ?_)
  refine (prob_or hF hσ (ps_msB hF hσ h0 a b (ε / 10) i)).trans (add_le_add le_rfl ?_)
  refine (prob_or hF hσ (ps_msC hF hσ h0 (a - ε / 10) i)).trans (add_le_add le_rfl ?_)
  refine (prob_or hF hσ (ps_msE (5 + ε / 10) i)).trans (add_le_add le_rfl ?_)
  refine (prob_or hF hσ (ps_msN hF hσ h0 _ (ε / 10) i)).trans (add_le_add le_rfl ?_)
  refine (prob_or hF hσ (ps_msP hF hσ _ (ε / 10) i)).trans (add_le_add le_rfl ?_)
  exact (prob_or hF hσ (ps_msL hσ h0 (c₁ - ε / 10) i)).trans (add_le_add le_rfl t)

private lemma ps_pick {M : ℕ} (T : ℕ → ℝ≥0∞) {P Q : ℝ≥0∞} {u v : ℝ} (hv : 0 ≤ v)
    (h1 : ENNReal.ofReal u ≤ P) (h2 : P ≤ Q + ∑ k ∈ Finset.range M, T k)
    (h3 : Q ≤ ENNReal.ofReal (1 / 2 * u)) (hu : 0 < u) (h4 : (M : ℝ) * v < 1 / 2 * u) :
    ∃ k ∈ Finset.range M, ENNReal.ofReal v ≤ T k := by
  by_contra hcon
  have hc : ∀ k ∈ Finset.range M, T k ≤ ENNReal.ofReal v := by
    intro k hk
    by_contra h
    exact hcon ⟨k, hk, (not_le.1 h).le⟩
  have hs : ∑ k ∈ Finset.range M, T k ≤ ENNReal.ofReal ((M : ℝ) * v) := by
    refine (Finset.sum_le_sum hc).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have h5 := h1.trans (h2.trans (add_le_add h3 hs))
  rw [← ENNReal.ofReal_add (by linarith) (by positivity)] at h5
  have h6 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  linarith

private lemma ps_M_le {a b ε : ℝ} (hε : 0 < ε) (hb : 0 < b) (ha1 : 1 ≤ a) (ha3 : a ≤ 3) {k : ℕ}
    (hk : k ∈ Finset.range (psM a b ε)) :
    (k : ℝ) * (ε / 10) ≤ a + ε / 10 - ((a + b - 4) / b - ε / 10) := by
  have h1 : (a + b - 4) / b ≤ 1 := by
    rw [div_le_one hb]
    linarith
  have h2 : k ≤ ⌊(a + ε / 10 - ((a + b - 4) / b - ε / 10)) / (ε / 10)⌋₊ :=
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact (le_div_iff₀ (by linarith)).1 ((Nat.le_floor_iff (div_nonneg (by linarith) (by linarith))).1 h2)

/-- One scale, once the exceptional events are small. -/
private lemma ps_scale {K : Set (Z 3 2)} {d b C₀ : ℝ}
    (hD : FiveData K σ d b C₀) (hd : 49 / 10 ≤ d) (hd5 : d ≤ 5) (hb : 19 / 10 ≤ b) (hb2 : b ≤ 2)
    {a c₁ : ℝ} (ho : flagFib.Often σ a) (ha3 : a ≤ 3) (h6 : 6 < d + a) (h4 : 4 < a + b)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (pA : PolyExc fun i ↦ flagFib.prob σ (evA flagFib σ d a (ε / 10) i))
    (pB : PolyExc fun i ↦ flagFib.prob σ (evB flagFib σ a b (ε / 10) i))
    (pC : PolyExc fun i ↦ flagFib.prob σ (evC flagFib σ (a - ε / 10) i))
    (pE : PolyExc fun i ↦ flagFib.prob σ (evE flagFib σ (5 + ε / 10) i))
    (pN : ∀ S, PolyExc fun i ↦ flagFib.prob σ (evN flagFib σ S (ε / 10) i))
    (pP : ∀ S, PolyExc fun i ↦ flagFib.prob σ (evP flagFib σ S (ε / 10) i))
    (pL : PolyExc fun i ↦ flagFib.prob σ (evL σ (c₁ - ε / 10) i)) :
    ∃ R η : ℝ, 10 ≤ R ∧ 0 < η ∧ η ≤ ε ∧ ∀ h₀ : ℝ, 0 < h₀ → ∃ (D C l h : ℝ) (X : Finset (Z 3 2))
      (f : Z 3 2 → Mat 3 2 → ℝ) (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)), h < h₀ ∧
        PlaneScale b a C l c₁ ε η R h X f G ∧ d - ε ≤ D ∧ D ≤ 5 + ε ∧ 0 ≤ C ∧
        C ≤ D * (1 - (d + a - 6) / (2 * d)) + a - 3 + 10 * ε ∧
        3.492 - a + (a + b - 4) / b - 10 * ε ≤ l ∧ l ≤ 5 := by
  obtain ⟨g1, g2⟩ := ps_f hd hd5 ha3 h6
  obtain ⟨N, hN1, hN⟩ := ps_N hD
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 243 + 3 * (N : ℝ) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (R + 240)
  obtain ⟨κ, hκ, hsm⟩ := ps_poly_small (ps_poly_add pA (ps_poly_add pB (ps_poly_add pC
    (ps_poly_add pE (ps_poly_add (pN (psIx 1 2 (n₁ + 1)))
      (ps_poly_add (pP (psIx 1 2 (n₁ + 1))) pL))))))
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min ε κ := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ lt_min hε hκ
  have hηκ : η ≤ κ := hη ▸ min_le_right _ _
  refine ⟨R, η, by linarith, hη0, hη ▸ min_le_left _ _, fun h₀ hh₀ ↦ ?_⟩
  have v1 := hsm (η / 2) (by linarith) (1 / 2) (by norm_num)
  have v2 : ∀ᶠ i : ℕ in atTop, (2 : ℝ)⁻¹ ^ i < h₀ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const hh₀
  have v3 := ps_small hε ((6 : ℝ) ^ (3.492 : ℝ)) one_pos
  have v4 := ps_small hε (|C₀| * (R + 40) ^ b) one_pos
  have v5 := ps_small (half_pos hη0) ((psM a b ε : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨i, i0, i1, i2, i3, i4, i5, i6⟩ :=
    ((ho (a + ε / 10) (by linarith) (η / 2) (by linarith)).and_eventually
      (v1.and (v2.and (v3.and (v4.and (v5.and (eventually_gt_atTop 0))))))).exists
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℝ) = (2 : ℝ) ^ i * N := ⟨2 ^ i * N, by push_cast; ring⟩
  have hle := ps_prob_le (c₁ := c₁) hD i6 hε (g2.trans (by norm_num)) hn hN (by linarith) hn₁
  obtain ⟨k, hk, hmass⟩ := ps_pick _ (Real.rpow_nonneg (ps_hpos i).le η) i0 hle i1 (ps_pos _) (by
    have e : ((2 : ℝ)⁻¹ ^ i) ^ η =
        (2 : ℝ) ^ (-(i : ℝ) * (η / 2)) * (2 : ℝ) ^ (-(i : ℝ) * (η / 2)) := by
      rw [ps_h, ps_mul]
      congr 1
      ring
    rw [e, ← mul_assoc]
    exact mul_lt_mul_of_pos_right i5 (ps_pos _))
  have hkM := ps_M_le hε (by linarith) (by linarith) ha3 hk
  have hk0 : 0 ≤ (k : ℝ) * (ε / 10) := by positivity
  have hcs := ps_cube_scale (R := R) hD.test i6 (Nat.cast_nonneg N) hn (by linarith)
    (by linarith) i3.le
  have hpl := ps_plane hD.test.mass_le hD.test.chart hcs
    (ps_base hD (by linarith) i4.le) hmass
  have hC1 : (5 + ε / 10) * (1 / 2) ≤ (5 + ε / 10) * (1 - (d + a - 6) / (2 * d)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨5 + ε / 10, psC d a ε, 3.492 - (k : ℝ) * (ε / 10), _, _, _, _, i2, hpl,
    by linarith, by linarith, ?_, ?_, by linarith, ?_⟩
  · unfold psC
    linarith
  · unfold psC
    linarith
  · norm_num at hk0 ⊢
    linarith

end Count

/-- At arbitrarily small scales there are cells for the count with planes, with bounds for their exponents. -/
theorem plane_select {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {d b C₀ : ℝ}
    (hD : FiveData K σ d b C₀) (hd : 49 / 10 ≤ d) (hd5 : d ≤ 5) (hb : 19 / 10 ≤ b) (hb2 : b ≤ 2)
    {a c₁ : ℝ} (ha : flagFib.Low σ a) (ho : flagFib.Often σ a) (ha3 : a ≤ 3) (h6 : 6 < d + a)
    (h4 : 4 < a + b) (hc : ∀ c < c₁, PolyExc fun i ↦ lineFib.prob σ fun θ _ z ↦
      (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (lineFib.fib σ θ) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ R η : ℝ, 10 ≤ R ∧ 0 < η ∧ η ≤ ε ∧ ∀ h₀ : ℝ, 0 < h₀ → ∃ (D C l h : ℝ) (X : Finset (Z 3 2))
      (f : Z 3 2 → Mat 3 2 → ℝ) (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)), h < h₀ ∧
        PlaneScale b a C l c₁ ε η R h X f G ∧ d - ε ≤ D ∧ D ≤ 5 + ε ∧ 0 ≤ C ∧
        C ≤ D * (1 - (d + a - 6) / (2 * d)) + a - 3 + 10 * ε ∧
        3.492 - a + (a + b - 4) / b - 10 * ε ≤ l ∧ l ≤ 5 := by
  have hF := flagFib_isFib
  have hσ := hD.test.mass_le
  have h0 := hD.test.chart
  have hε' : 0 < ε / 10 := by linarith
  have c1 : a ≤ ((1 : ℕ) : ℝ) + 2 := by push_cast; linarith
  have c2 : 2 * (((1 : ℕ) : ℝ) + 2) < d + a := by push_cast; linarith
  exact ps_scale hD hd hd5 hb hb2 ho ha3 h6 h4 hε hε1
    (first_comparison hF hD hd hd5 ha c1 c2 hε')
    (second_comparison hF hD hb hb2 ha c1 h4 hε')
    (ha _ (by linarith)) (ps_polyE hF hD hε') (fun S ↦ ps_polyN hF hσ h0 S hε')
    (fun S ↦ ps_polyP hF hD S hε')
    (ps_polyL hσ h0 (hc _ (by linarith)))

/-- The threshold for planes is close to its starting value. -/
theorem flag_lower {K : Set (Z 3 2)} {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {d b C₀ : ℝ}
    (hD : FiveData K σ d b C₀) (hd : 498 / 100 ≤ d) (hd5 : d ≤ 5) {a : ℝ} (ha : flagFib.Low σ a)
    (ho : flagFib.Often σ a) (ha3 : a ≤ 3) (h6 : 6 < d + a)
    (hc : ∀ c < (d + 2 * 3.492) / 3, PolyExc fun i ↦ flagFib.prob σ fun θ _ z ↦
      (2 : ℝ) ^ (-(i : ℝ) * c) < cm i (flagFib.fib σ θ) z) : 29 / 10 < a := by
  by_contra hcon
  have ha2 : a ≤ 29 / 10 := not_lt.1 hcon
  have hF := flagFib_isFib
  have hσ := hD.test.mass_le
  have h0 := hD.test.chart
  have hd' : 49 / 10 ≤ d := by linarith
  have c1 : a ≤ ((1 : ℕ) : ℝ) + 2 := by push_cast; linarith
  have c2 : 2 * (((1 : ℕ) : ℝ) + 2) < d + a := by push_cast; linarith
  have pA : PolyExc fun i ↦ flagFib.prob σ (evA flagFib σ d a (1 / 10000) i) :=
    first_comparison hF hD hd' hd5 ha c1 c2 (by norm_num)
  have pD : PolyExc fun i ↦ flagFib.prob σ (evD flagFib σ ((d + 2 * 3.492) / 3 - 1 / 10000) i) :=
    hc _ (by linarith)
  have pE : PolyExc fun i ↦ flagFib.prob σ (evE flagFib σ (5 + 1 / 10000) i) :=
    ps_polyE hF hD (by norm_num)
  obtain ⟨κ, hκ, hsm⟩ := ps_poly_small (ps_poly_add pA (ps_poly_add pD pE))
  have hev := hsm (κ / 2) (by linarith) (1 / 2) (by norm_num)
  obtain ⟨i, hi1, hi2, hi3⟩ := ((ho (a + 1 / 10000) (by linarith) (κ / 2) (by linarith)).and_eventually
    (hev.and (eventually_gt_atTop 0))).exists
  have hcl : ∀ θ B z, evC flagFib σ (a + 1 / 10000) i θ B z →
      evA flagFib σ d a (1 / 10000) i θ B z ∨
        (evD flagFib σ ((d + 2 * 3.492) / 3 - 1 / 10000) i θ B z ∨
          evE flagFib σ (5 + 1 / 10000) i θ B z) := by
    intro θ B z hC
    by_contra hn
    have nA := ps_A fun h ↦ hn (Or.inl h)
    have nD : ¬ evD flagFib σ ((d + 2 * 3.492) / 3 - 1 / 10000) i θ B z :=
      fun h ↦ hn (Or.inr (Or.inl h))
    have nE : ¬ evE flagFib σ (5 + 1 / 10000) i θ B z := fun h ↦ hn (Or.inr (Or.inr h))
    have hC' : (2 : ℝ) ^ (-(i : ℝ) * (a + 1 / 10000)) <
      cm i (flagFib.out σ θ) (flagFib.quo θ z) := hC
    have u1 : cm i (flagFib.fib σ θ) z ≤
      (2 : ℝ) ^ (-(i : ℝ) * ((d + 2 * 3.492) / 3 - 1 / 10000)) := not_lt.1 nD
    have u2 : (2 : ℝ) ^ (-(i : ℝ) * (5 + 1 / 10000)) ≤ cm i (avg σ) z := not_lt.1 nE
    obtain ⟨f1, f2⟩ := ps_f hd' hd5 ha3 h6
    have low := ps_lower (by linarith) nA u2 hC'.le
    have key := ps_ge_of hi3 (low.trans u1)
    norm_num at key
    linarith
  have h1 : flagFib.prob σ (evC flagFib σ (a + 1 / 10000) i) ≤
      flagFib.prob σ (evA flagFib σ d a (1 / 10000) i) +
        (flagFib.prob σ (evD flagFib σ ((d + 2 * 3.492) / 3 - 1 / 10000) i) +
          flagFib.prob σ (evE flagFib σ (5 + 1 / 10000) i)) :=
    (prob_mono hcl).trans ((prob_or hF hσ (ps_msA hF hσ h0 d a (1 / 10000) i)).trans
      (add_le_add le_rfl (prob_or hF hσ (ps_msD hF hσ h0 _ i))))
  have hp := ps_pos (-(i : ℝ) * (κ / 2))
  have h2 : ENNReal.ofReal (1 / 2 * (2 : ℝ) ^ (-(i : ℝ) * (κ / 2))) <
      ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (κ / 2))) :=
    (ENNReal.ofReal_lt_ofReal_iff hp).2 (by linarith)
  exact absurd ((hi1.trans h1).trans hi2) (not_le.2 h2)

end KPlane
