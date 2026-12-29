-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Annulus
public import KPlaneVisibility.SourceAE
public import KPlaneVisibility.SeqBound

/-!
# The projection pairing estimate (Lemma 2.1)

The form of Lemma 2.1 that the proofs use, in graph coordinates: a Gaussian mollifier, dyadic scales, and a
given correlation exponent of the projected test.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-! ### Real arithmetic -/

private lemma inv_two_pow_rpow (i : ℕ) (x : ℝ) :
    ((2 : ℝ)⁻¹ ^ i) ^ x = (2 : ℝ) ^ (-(i : ℝ) * x) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [Real.rpow_mul h2, Real.rpow_neg h2, Real.rpow_natCast, inv_pow]

private lemma four_rpow (i : ℕ) (b : ℝ) :
    (4 : ℝ) ^ (-(i : ℝ) * b) = (2 : ℝ) ^ (-(i : ℝ) * (2 * b)) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul h2]
  congr 1
  ring

private lemma exists_eps (X : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ∀ j : ℕ, (X - ε') / 2 ≠ j := by
  have h0 : 0 < min ε 1 := lt_min hε one_pos
  by_cases h : ∃ j : ℕ, (X - min ε 1) / 2 = j
  · obtain ⟨j, hj⟩ := h
    refine ⟨min ε 1 / 2, by linarith, by linarith [min_le_left ε 1], fun l hl => ?_⟩
    have h1 : min ε 1 ≤ 1 := min_le_right _ _
    have h3 : (j : ℝ) < l := by linarith
    have h4 : (l : ℝ) < j + 1 := by linarith
    have h5 : j < l := by exact_mod_cast h3
    have h6 : l < j + 1 := by exact_mod_cast h4
    omega
  · exact ⟨min ε 1, h0, min_le_left _ _, fun j hj => h ⟨j, hj⟩⟩

private lemma alg_sqrt {n a b A B s : ℝ} (hab : 0 ≤ a * b) (hAB : A * B ≤ s ^ 2) :
    n * (a * A) * (n * (b * B)) ≤ (n * √(a * b) * s) ^ 2 := by
  calc n * (a * A) * (n * (b * B)) = (n ^ 2 * (a * b)) * (A * B) := by ring
    _ ≤ (n ^ 2 * (a * b)) * s ^ 2 :=
        mul_le_mul_of_nonneg_left hAB (mul_nonneg (sq_nonneg n) hab)
    _ = (n * √(a * b) * s) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hab]

private lemma sqrt_arith (i : ℕ) {n a b u v w : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (huv : 2 * w ≤ u + v) :
    √(n * (a * (2 : ℝ) ^ (-(i : ℝ) * u))) * √(n * (b * (2 : ℝ) ^ (-(i : ℝ) * v))) ≤
      (n * √(a * b)) * (2 : ℝ) ^ (-(i : ℝ) * w) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hA : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℝ) * u) := Real.rpow_pos_of_pos h2 _
  have hs : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℝ) * w) := Real.rpow_pos_of_pos h2 _
  have hAB : (2 : ℝ) ^ (-(i : ℝ) * u) * (2 : ℝ) ^ (-(i : ℝ) * v) ≤
      ((2 : ℝ) ^ (-(i : ℝ) * w)) ^ 2 := by
    rw [← Real.rpow_add h2, sq, ← Real.rpow_add h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [mul_le_mul_of_nonneg_left huv hi])
  have hl : 0 ≤ n * (a * (2 : ℝ) ^ (-(i : ℝ) * u)) := mul_nonneg hn (mul_nonneg ha hA.le)
  rw [← Real.sqrt_mul hl]
  exact Real.sqrt_le_iff.2
    ⟨mul_nonneg (mul_nonneg hn (Real.sqrt_nonneg _)) hs.le, alg_sqrt (mul_nonneg ha hb) hAB⟩

private lemma alg_near {A B A' B' a D s : ℝ} (h : A * B ≤ A' * B') (h0 : 0 ≤ a * D * s) :
    A * (a * (D * B) * s) ≤ A' * (a * D * s) * B' := by
  calc A * (a * (D * B) * s) = (A * B) * (a * D * s) := by ring
    _ ≤ (A' * B') * (a * D * s) := mul_le_mul_of_nonneg_right h h0
    _ = A' * (a * D * s) * B' := by ring

private lemma near_arith {r i M m : ℕ} (hi : i ≤ r + M) {d w R a s : ℝ} (hw : w ≤ d - m)
    (hR : 0 < R) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * (a * (R * (2 : ℝ)⁻¹ ^ r) ^ d * s) ≤
      ((2 : ℝ) ^ ((M : ℝ) * m) * (a * R ^ d * s)) * (2 : ℝ) ^ (-(r : ℝ) * w) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hp : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ r := by positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hi' : (i : ℝ) ≤ r + M := by exact_mod_cast hi
  have hRd : 0 ≤ R ^ d := Real.rpow_nonneg hR.le _
  rw [inv_two_pow_rpow i (-(m : ℝ)), Real.mul_rpow hR.le hp, inv_two_pow_rpow r d]
  have h : (2 : ℝ) ^ (-(i : ℝ) * (-(m : ℝ))) * (2 : ℝ) ^ (-(r : ℝ) * d) ≤
      (2 : ℝ) ^ ((M : ℝ) * m) * (2 : ℝ) ^ (-(r : ℝ) * w) := by
    rw [← Real.rpow_add h2, ← Real.rpow_add h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [mul_le_mul_of_nonneg_right hi' hm, mul_le_mul_of_nonneg_left hw hr])
  exact alg_near h (mul_nonneg (mul_nonneg ha hRd) hs)

private lemma exp_arg_aux {δ q p : ℝ} (h : q * p = 1) (h2 : 2 * p ≠ 0) :
    -δ ^ 2 / (2 * p) = -(δ ^ 2 / 2 * q) := by
  rw [div_eq_iff h2]
  linear_combination (δ ^ 2) * h

private lemma exp_arg {δ q : ℝ} (hq : q ≠ 0) : -δ ^ 2 / (2 * q⁻¹) = -(δ ^ 2 / 2 * q) :=
  exp_arg_aux (mul_inv_cancel₀ hq) (mul_ne_zero (by norm_num) (inv_ne_zero hq))

private lemma tail_tendsto {m : ℕ} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) {sp : ℕ → ℝ}
    (h : ∀ i : ℕ, |sp i| ≤ ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) *
      (Real.exp (-δ ^ 2 / (2 * ((2 : ℝ)⁻¹ ^ i) ^ 2)) * C)) (N : ℕ) :
    Tendsto (fun i : ℕ ↦ (4 : ℝ) ^ (N * i) * sp i) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ ^ 2 / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hx : Tendsto (fun i : ℕ => c * (4 : ℝ) ^ i) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).const_mul_atTop hc0
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + m)).comp hx).const_mul
    (C / c ^ (N + m))
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun i => ?_) hlim
  have hp4 : (0 : ℝ) < (4 : ℝ) ^ (N * i) := by positivity
  have hq : (0 : ℝ) < (4 : ℝ) ^ i := by positivity
  have ht2 : ((2 : ℝ)⁻¹ ^ i) ^ 2 = ((4 : ℝ) ^ i)⁻¹ := by
    have h1 : ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ := by norm_num
    rw [← pow_mul, mul_comm i 2, pow_mul, h1, inv_pow]
  have hT : ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) = ((2 : ℝ) ^ i) ^ m := by
    have h1 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ i := by positivity
    rw [Real.rpow_neg h1, Real.rpow_natCast, inv_pow, inv_pow, inv_inv]
  have h24 : ((2 : ℝ) ^ i) ^ m ≤ ((4 : ℝ) ^ i) ^ m :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) i) m
  have hN : (4 : ℝ) ^ (N * i) = ((4 : ℝ) ^ i) ^ N := by rw [mul_comm, pow_mul]
  have hi := h i
  rw [ht2, hT, exp_arg hq.ne', ← hc] at hi
  have hE : 0 ≤ Real.exp (-(c * (4 : ℝ) ^ i)) * C := mul_nonneg (Real.exp_pos _).le hC
  have hcn : c ^ (N + m) ≠ 0 := (pow_pos hc0 _).ne'
  have key : (4 : ℝ) ^ (N * i) * |sp i| ≤
      C / c ^ (N + m) * ((c * (4 : ℝ) ^ i) ^ (N + m) * Real.exp (-(c * (4 : ℝ) ^ i))) := by
    calc (4 : ℝ) ^ (N * i) * |sp i|
        ≤ (4 : ℝ) ^ (N * i) *
          (((2 : ℝ) ^ i) ^ m * (Real.exp (-(c * (4 : ℝ) ^ i)) * C)) :=
          mul_le_mul_of_nonneg_left hi hp4.le
      _ ≤ (4 : ℝ) ^ (N * i) *
          (((4 : ℝ) ^ i) ^ m * (Real.exp (-(c * (4 : ℝ) ^ i)) * C)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h24 hE) hp4.le
      _ = ((4 : ℝ) ^ i) ^ (N + m) * (Real.exp (-(c * (4 : ℝ) ^ i)) * C) := by
          rw [hN, pow_add, mul_assoc]
      _ = C / c ^ (N + m) *
          ((c * (4 : ℝ) ^ i) ^ (N + m) * Real.exp (-(c * (4 : ℝ) ^ i))) := by
          rw [mul_pow, div_mul_eq_mul_div, eq_div_iff hcn]
          generalize Real.exp (-(c * (4 : ℝ) ^ i)) = e
          generalize ((4 : ℝ) ^ i) ^ (N + m) = q
          ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp4]
  exact key

/-! ### Sums -/

private lemma dop_sum {ι : Type*} (M : ℕ) (T : Finset ι) (f : ι → ℕ → ℝ) (i : ℕ) :
    dop M (fun l => ∑ p ∈ T, f p l) i = ∑ p ∈ T, dop M (f p) i := by
  induction M generalizing i with
  | zero => rfl
  | succ j ih =>
    show dop j (fun l => ∑ p ∈ T, f p l) (i + 1) -
        (4 : ℝ)⁻¹ ^ j * dop j (fun l => ∑ p ∈ T, f p l) i =
      ∑ p ∈ T, (dop j (f p) (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j (f p) i)
    rw [ih, ih, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma cs_sum {ι : Type*} [AddCommGroup ι] (Q D : Finset ι) (x y : ι → ℝ)
    (hx : ∀ q, 0 ≤ x q) (hy : ∀ q, 0 ≤ y q) {X Y : ℝ} (hX : ∑ q ∈ Q, x q ≤ X)
    (hY : ∀ e ∈ D, ∑ q ∈ Q, y (q + e) ≤ Y) :
    ∑ p ∈ Q ×ˢ D, √(x p.1) * √(y (p.1 + p.2)) ≤ √((D.card : ℝ) * X) * √((D.card : ℝ) * Y) := by
  refine (Real.sum_sqrt_mul_sqrt_le (Q ×ˢ D) (f := fun p => x p.1) (g := fun p => y (p.1 + p.2))
    (fun p => hx p.1) (fun p => hy (p.1 + p.2))).trans ?_
  refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  · rw [Finset.sum_product_right]
    exact (Finset.sum_le_card_nsmul D _ X fun e _ => hX).trans_eq (nsmul_eq_mul _ _)
  · rw [Finset.sum_product_right]
    exact (Finset.sum_le_card_nsmul D _ Y fun e he => hY e he).trans_eq (nsmul_eq_mul _ _)

/-! ### Cells -/

private abbrev Ix (k m : ℕ) : Type := (Fin k → ℤ) × (Fin m → ℤ)

/-- Index differences of adjacent cubes. -/
private def adjD (k m : ℕ) : Finset (Ix k m) :=
  Fintype.piFinset (fun _ : Fin k => Finset.Icc (-1 : ℤ) 1) ×ˢ
    Fintype.piFinset (fun _ : Fin m => Finset.Icc (-1 : ℤ) 1)

private lemma floor_adj {x y : ℝ} (h : |x - y| < 1) : ⌊y⌋ - ⌊x⌋ ∈ Finset.Icc (-1 : ℤ) 1 := by
  have h' := abs_lt.1 h
  have a1 := Int.floor_le x
  have a2 := Int.lt_floor_add_one x
  have b1 := Int.floor_le y
  have b2 := Int.lt_floor_add_one y
  have c1 : (⌊x⌋ : ℝ) < (⌊y⌋ : ℝ) + 2 := by linarith [h'.1, h'.2]
  have c2 : (⌊y⌋ : ℝ) < (⌊x⌋ : ℝ) + 2 := by linarith [h'.1, h'.2]
  have d1 : ⌊x⌋ < ⌊y⌋ + 2 := by exact_mod_cast c1
  have d2 : ⌊y⌋ < ⌊x⌋ + 2 := by exact_mod_cast c2
  rw [Finset.mem_Icc]
  constructor <;> omega

private lemma abs_lt_two {x y : ℝ} (h : ⌊y⌋ - ⌊x⌋ ∈ Finset.Icc (-1 : ℤ) 1) : |x - y| < 2 := by
  rw [Finset.mem_Icc] at h
  have a1 := Int.floor_le x
  have a2 := Int.lt_floor_add_one x
  have b1 := Int.floor_le y
  have b2 := Int.lt_floor_add_one y
  have d1 : ⌊x⌋ ≤ ⌊y⌋ + 1 := by linarith [h.1]
  have d2 : ⌊y⌋ ≤ ⌊x⌋ + 1 := by linarith [h.2]
  have c1 : (⌊x⌋ : ℝ) ≤ (⌊y⌋ : ℝ) + 1 := by exact_mod_cast d1
  have c2 : (⌊y⌋ : ℝ) ≤ (⌊x⌋ : ℝ) + 1 := by exact_mod_cast d2
  rw [abs_lt]
  constructor <;> linarith

private lemma floor_bd {x B : ℝ} (h : |x| ≤ B) :
    ⌊x⌋ ∈ Finset.Icc (-(⌈B⌉ + 1)) (⌈B⌉ + 1) := by
  have h' := abs_le.1 h
  have hB := Int.le_ceil B
  have a1 := Int.floor_le x
  rw [Finset.mem_Icc]
  constructor
  · refine Int.le_floor.2 ?_
    push_cast
    linarith [h'.1]
  · have : (⌊x⌋ : ℝ) ≤ (⌈B⌉ : ℝ) + 1 := by linarith [h'.2]
    exact_mod_cast this

private lemma pow_mul_inv_pow (r : ℕ) : (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]

private lemma coord_lt {n r : ℕ} {x y : E n} (h : ‖x - y‖ < (2 : ℝ)⁻¹ ^ r) (i : Fin n) :
    |(2 : ℝ) ^ r * x i - (2 : ℝ) ^ r * y i| < 1 := by
  have h1 : |x i - y i| ≤ ‖x - y‖ := by
    have h0 := PiLp.norm_apply_le (x - y) i
    rw [Real.norm_eq_abs] at h0
    exact h0
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos h2]
  calc (2 : ℝ) ^ r * |x i - y i| < (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r :=
        mul_lt_mul_of_pos_left (h1.trans_lt h) h2
    _ = 1 := pow_mul_inv_pow r

private lemma coord_bd {n r : ℕ} {x : E n} {B : ℝ} (h : ‖x‖ ≤ B) (i : Fin n) :
    |(2 : ℝ) ^ r * x i| ≤ (2 : ℝ) ^ r * B := by
  have h1 : |x i| ≤ ‖x‖ := by
    have h0 := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at h0
    exact h0
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  rw [abs_mul, abs_of_pos h2]
  exact mul_le_mul_of_nonneg_left (h1.trans h) h2.le

private lemma coord_le {n r : ℕ} {x y : E n} {i : Fin n}
    (h : ⌊(2 : ℝ) ^ r * y i⌋ - ⌊(2 : ℝ) ^ r * x i⌋ ∈ Finset.Icc (-1 : ℤ) 1) :
    |(x - y) i| ≤ 2 * (2 : ℝ)⁻¹ ^ r := by
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  have h7 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ r := by positivity
  have h3 := abs_lt_two h
  rw [← mul_sub, abs_mul, abs_of_pos h2] at h3
  have h5 : |(x - y) i| = |x i - y i| := rfl
  have h6 : |x i - y i| = (2 : ℝ)⁻¹ ^ r * ((2 : ℝ) ^ r * |x i - y i|) := by
    rw [← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ r), pow_mul_inv_pow, one_mul]
  calc |(x - y) i| = (2 : ℝ)⁻¹ ^ r * ((2 : ℝ) ^ r * |x i - y i|) := h5.trans h6
    _ ≤ (2 : ℝ)⁻¹ ^ r * 2 := mul_le_mul_of_nonneg_left h3.le h7
    _ = 2 * (2 : ℝ)⁻¹ ^ r := mul_comm _ _

private lemma norm_le_coord {n : ℕ} (v : E n) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, |v i| ≤ s) :
    ‖v‖ ≤ ((n : ℝ) + 1) * s := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin n, s ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = n * s ^ 2 := by simp
    _ ≤ (((n : ℝ) + 1) * s) ^ 2 := by
          nlinarith [sq_nonneg s, mul_nonneg hn (sq_nonneg s),
            mul_nonneg (mul_nonneg hn hn) (sq_nonneg s)]
private lemma sub_cell_mem {r : ℕ} {z w : Z k m} (h : ‖z - w‖ < (2 : ℝ)⁻¹ ^ r) :
    cell r w - cell r z ∈ adjD k m := by
  have h1 : ‖z.1 - w.1‖ < (2 : ℝ)⁻¹ ^ r := lt_of_le_of_lt (norm_fst_le (z - w)) h
  have h2 : ‖z.2 - w.2‖ < (2 : ℝ)⁻¹ ^ r := lt_of_le_of_lt (norm_snd_le (z - w)) h
  have e1 : ∀ i : Fin k, ⌊(2 : ℝ) ^ r * w.1 i⌋ - ⌊(2 : ℝ) ^ r * z.1 i⌋ ∈
      Finset.Icc (-1 : ℤ) 1 := fun i => floor_adj (coord_lt h1 i)
  have e2 : ∀ i : Fin m, ⌊(2 : ℝ) ^ r * w.2 i⌋ - ⌊(2 : ℝ) ^ r * z.2 i⌋ ∈
      Finset.Icc (-1 : ℤ) 1 := fun i => floor_adj (coord_lt h2 i)
  unfold adjD
  exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 e1, Fintype.mem_piFinset.2 e2⟩

private lemma dist_of_adj {r : ℕ} {z w : Z k m} (h : cell r w - cell r z ∈ adjD k m) :
    ‖z - w‖ ≤ (2 * ((k : ℝ) + m + 1)) * (2 : ℝ)⁻¹ ^ r := by
  unfold adjD at h
  have h' := Finset.mem_product.1 h
  have h1 : ∀ i : Fin k, ⌊(2 : ℝ) ^ r * w.1 i⌋ - ⌊(2 : ℝ) ^ r * z.1 i⌋ ∈
      Finset.Icc (-1 : ℤ) 1 := Fintype.mem_piFinset.1 h'.1
  have h2 : ∀ i : Fin m, ⌊(2 : ℝ) ^ r * w.2 i⌋ - ⌊(2 : ℝ) ^ r * z.2 i⌋ ∈
      Finset.Icc (-1 : ℤ) 1 := Fintype.mem_piFinset.1 h'.2
  have hs : (0 : ℝ) ≤ 2 * (2 : ℝ)⁻¹ ^ r := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e1 : ‖z.1 - w.1‖ ≤ ((k : ℝ) + 1) * (2 * (2 : ℝ)⁻¹ ^ r) :=
    norm_le_coord _ hs fun i => coord_le (h1 i)
  have e2 : ‖z.2 - w.2‖ ≤ ((m : ℝ) + 1) * (2 * (2 : ℝ)⁻¹ ^ r) :=
    norm_le_coord _ hs fun i => coord_le (h2 i)
  refine norm_prod_le_iff.2 ⟨le_trans e1 ?_, le_trans e2 ?_⟩
  · nlinarith [mul_nonneg hm hs]
  · nlinarith [mul_nonneg hk hs]

private lemma exists_cells {K : Set (Z k m)} (hK : IsCompact K) (r : ℕ) :
    ∃ Q : Finset (Ix k m), ∀ z ∈ K, cell r z ∈ Q := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  refine ⟨Fintype.piFinset (fun _ : Fin k =>
      Finset.Icc (-(⌈(2 : ℝ) ^ r * B⌉ + 1)) (⌈(2 : ℝ) ^ r * B⌉ + 1)) ×ˢ
    Fintype.piFinset (fun _ : Fin m =>
      Finset.Icc (-(⌈(2 : ℝ) ^ r * B⌉ + 1)) (⌈(2 : ℝ) ^ r * B⌉ + 1)), fun z hz => ?_⟩
  have e1 : ∀ i : Fin k, ⌊(2 : ℝ) ^ r * z.1 i⌋ ∈
      Finset.Icc (-(⌈(2 : ℝ) ^ r * B⌉ + 1)) (⌈(2 : ℝ) ^ r * B⌉ + 1) :=
    fun i => floor_bd (coord_bd ((norm_fst_le z).trans (hB z hz)) i)
  have e2 : ∀ i : Fin m, ⌊(2 : ℝ) ^ r * z.2 i⌋ ∈
      Finset.Icc (-(⌈(2 : ℝ) ^ r * B⌉ + 1)) (⌈(2 : ℝ) ^ r * B⌉ + 1) :=
    fun i => floor_bd (coord_bd ((norm_snd_le z).trans (hB z hz)) i)
  exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 e1, Fintype.mem_piFinset.2 e2⟩

private lemma measurable_cell' (j : ℕ) : Measurable (cell (k := k) (m := m) j) := by
  have h1 : ∀ i : Fin k, Measurable (fun z : Z k m => ⌊(2 : ℝ) ^ j * z.1 i⌋) := fun i =>
    Int.measurable_floor.comp
      ((by fun_prop : Continuous (fun z : Z k m => (2 : ℝ) ^ j * z.1 i)).measurable)
  have h2 : ∀ i : Fin m, Measurable (fun z : Z k m => ⌊(2 : ℝ) ^ j * z.2 i⌋) := fun i =>
    Int.measurable_floor.comp
      ((by fun_prop : Continuous (fun z : Z k m => (2 : ℝ) ^ j * z.2 i)).measurable)
  exact (measurable_pi_iff.2 h1).prodMk (measurable_pi_iff.2 h2)

private lemma measurableSet_cube' (j : ℕ) (q : Ix k m) :
    MeasurableSet (cube (k := k) (m := m) j q) :=
  measurable_cell' j (measurableSet_singleton q)

/-- Pairs of points in adjacent cubes, the first one with index in `Q`. -/
private def nearS (r : ℕ) (Q : Finset (Ix k m)) : Set (Z k m × Z k m) :=
  ⋃ p ∈ Q ×ˢ adjD k m, cube r p.1 ×ˢ cube r (p.1 + p.2)

private lemma measurableSet_nearS (r : ℕ) (Q : Finset (Ix k m)) : MeasurableSet (nearS r Q) := by
  unfold nearS
  exact Finset.measurableSet_biUnion _ fun p _ =>
    (measurableSet_cube' r p.1).prod (measurableSet_cube' r (p.1 + p.2))

private lemma nearS_dist {r : ℕ} {Q : Finset (Ix k m)} {x : Z k m × Z k m} (hx : x ∈ nearS r Q) :
    ‖x.1 - x.2‖ ≤ (2 * ((k : ℝ) + m + 1)) * (2 : ℝ)⁻¹ ^ r := by
  unfold nearS at hx
  obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.1 hx
  have h1 : cell r x.1 = p.1 := (Set.mem_prod.1 hx).1
  have h2 : cell r x.2 = p.1 + p.2 := (Set.mem_prod.1 hx).2
  refine dist_of_adj ?_
  rw [h1, h2, add_sub_cancel_left]
  exact (Finset.mem_product.1 hp).2

private lemma mem_nearS {r : ℕ} {Q : Finset (Ix k m)} {x : Z k m × Z k m} (hQ : cell r x.1 ∈ Q)
    (h : ‖x.1 - x.2‖ < (2 : ℝ)⁻¹ ^ r) : x ∈ nearS r Q := by
  unfold nearS
  refine Set.mem_iUnion₂.2 ⟨(cell r x.1, cell r x.2 - cell r x.1),
    Finset.mem_product.2 ⟨hQ, sub_cell_mem h⟩, Set.mem_prod.2 ⟨?_, ?_⟩⟩
  · show cell r x.1 = cell r x.1
    rfl
  · show cell r x.2 = cell r x.1 + (cell r x.2 - cell r x.1)
    exact (add_sub_cancel _ _).symm

private lemma pair_disj (r : ℕ) (T : Finset (Ix k m × Ix k m)) :
    Set.Pairwise (T : Set (Ix k m × Ix k m)) (Function.onFun Disjoint
      (fun p : Ix k m × Ix k m =>
        (cube r p.1 ×ˢ cube r (p.1 + p.2) : Set (Z k m × Z k m)))) := by
  intro p _ p' _ hne
  show Disjoint (cube r p.1 ×ˢ cube r (p.1 + p.2) : Set (Z k m × Z k m))
    (cube r p'.1 ×ˢ cube r (p'.1 + p'.2))
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  have h1 : cell r x.1 = p.1 := (Set.mem_prod.1 hx).1
  have h2 : cell r x.2 = p.1 + p.2 := (Set.mem_prod.1 hx).2
  have h1' : cell r x.1 = p'.1 := (Set.mem_prod.1 hx').1
  have h2' : cell r x.2 = p'.1 + p'.2 := (Set.mem_prod.1 hx').2
  have e1 : p.1 = p'.1 := h1.symm.trans h1'
  have e2 : p.2 = p'.2 := by
    have h3 : p.1 + p.2 = p'.1 + p'.2 := h2.symm.trans h2'
    rw [e1] at h3
    exact add_left_cancel h3
  exact Prod.ext e1 e2

private lemma diag_disj (r : ℕ) (Q : Finset (Ix k m)) (e : Ix k m) :
    Set.Pairwise (Q : Set (Ix k m)) (Function.onFun Disjoint
      (fun q : Ix k m => (cube r (q + e) ×ˢ cube r (q + e) : Set (Z k m × Z k m)))) := by
  intro p _ p' _ hne
  show Disjoint (cube r (p + e) ×ˢ cube r (p + e) : Set (Z k m × Z k m))
    (cube r (p' + e) ×ˢ cube r (p' + e))
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  have h1 : cell r x.1 = p + e := (Set.mem_prod.1 hx).1
  have h1' : cell r x.1 = p' + e := (Set.mem_prod.1 hx').1
  exact add_right_cancel (h1.symm.trans h1')

/-! ### The Gaussian kernel on pairs -/

private noncomputable def gk (A : Mat k m) (t : ℝ) (p : Z k m × Z k m) : ℝ :=
  Real.exp (-‖PA A p.1 - PA A p.2‖ ^ 2 / (2 * t ^ 2))

private lemma continuous_PA' (A : Mat k m) : Continuous (PA A) := by
  have h : Continuous (Matrix.toEuclideanLin A) :=
    LinearMap.continuous_of_finiteDimensional _
  show Continuous (fun z : Z k m => z.2 - Matrix.toEuclideanLin A z.1)
  exact continuous_snd.sub (h.comp continuous_fst)

private lemma gk_pos (A : Mat k m) (t : ℝ) (p : Z k m × Z k m) : 0 < gk A t p := Real.exp_pos _

private lemma gauss_le_one (a t : ℝ) : Real.exp (-a ^ 2 / (2 * t ^ 2)) ≤ 1 :=
  Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg a)) (by positivity))

private lemma norm_gk_le (A : Mat k m) (t : ℝ) (p : Z k m × Z k m) : ‖gk A t p‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (gk_pos A t p).le]
  exact gauss_le_one _ _

private lemma continuous_diffPA (A : Mat k m) :
    Continuous (fun p : Z k m × Z k m => ‖PA A p.1 - PA A p.2‖) :=
  (((continuous_PA' A).comp continuous_fst).sub ((continuous_PA' A).comp continuous_snd)).norm

private lemma continuous_gk (A : Mat k m) (t : ℝ) : Continuous (gk A t) := by
  show Continuous (fun p : Z k m × Z k m =>
    Real.exp (-‖PA A p.1 - PA A p.2‖ ^ 2 / (2 * t ^ 2)))
  exact Real.continuous_exp.comp ((((continuous_diffPA A).pow 2).neg).div_const _)

private lemma integrable_gk (A : Mat k m) (t : ℝ) (ρ : Measure (Z k m × Z k m))
    [IsFiniteMeasure ρ] : Integrable (gk A t) ρ :=
  Integrable.of_bound (continuous_gk A t).aestronglyMeasurable 1
    (Eventually.of_forall fun p => norm_gk_le A t p)

private lemma gE_restrict (A : Mat k m) (t : ℝ) (μ σ : Measure (Z k m)) [IsFiniteMeasure μ]
    [IsFiniteMeasure σ] (s u : Set (Z k m)) :
    gE t ((μ.restrict s).map (PA A)) ((σ.restrict u).map (PA A)) =
      ∫ p in s ×ˢ u, gk A t p ∂(μ.prod σ) := by
  have hP : Measurable (PA A) := (continuous_PA' A).measurable
  haveI := Measure.isFiniteMeasure_map (μ.restrict s) (PA A)
  haveI := Measure.isFiniteMeasure_map (σ.restrict u) (PA A)
  have hg : Continuous (fun q : E m × E m => Real.exp (-‖q.1 - q.2‖ ^ 2 / (2 * t ^ 2))) :=
    Real.continuous_exp.comp
      ((((continuous_fst.sub continuous_snd).norm.pow 2).neg).div_const _)
  have hint : Integrable (fun q : E m × E m => Real.exp (-‖q.1 - q.2‖ ^ 2 / (2 * t ^ 2)))
      (((μ.restrict s).map (PA A)).prod ((σ.restrict u).map (PA A))) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact gauss_le_one _ _)
  have h2 : gE t ((μ.restrict s).map (PA A)) ((σ.restrict u).map (PA A)) =
      ∫ q, Real.exp (-‖q.1 - q.2‖ ^ 2 / (2 * t ^ 2))
        ∂(((μ.restrict s).map (PA A)).prod ((σ.restrict u).map (PA A))) :=
    (integral_prod _ hint).symm
  have h3 : ((μ.restrict s).map (PA A)).prod ((σ.restrict u).map (PA A)) =
      ((μ.prod σ).restrict (s ×ˢ u)).map (Prod.map (PA A) (PA A)) := by
    rw [Measure.map_prod_map _ _ hP hP, Measure.prod_restrict]
  rw [h2, h3]
  exact integral_map (hP.prodMap hP).aemeasurable hg.aestronglyMeasurable

private lemma gE_full (A : Mat k m) (t : ℝ) (μ σ : Measure (Z k m)) [IsFiniteMeasure μ]
    [IsFiniteMeasure σ] :
    gE t (μ.map (PA A)) (σ.map (PA A)) = ∫ p, gk A t p ∂(μ.prod σ) := by
  have h := gE_restrict A t μ σ univ univ
  simp only [Measure.restrict_univ, univ_prod_univ] at h
  exact h

private lemma gE_nonneg' (t : ℝ) (α β : Measure (E m)) : 0 ≤ gE t α β := by
  unfold gE
  exact integral_nonneg fun x => integral_nonneg fun y => (Real.exp_pos _).le

private lemma SE_nonneg' (M : ℕ) (t : ℝ) (α : Measure (E m)) : 0 ≤ SE M t α := by
  unfold SE
  refine integral_nonneg fun ξ => ?_
  show (0 : ℝ) ≤ ‖charFun α ξ‖ ^ 2 * (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * M) *
    Real.exp (-(4 : ℝ)⁻¹ ^ M * (t ^ 2 * ‖ξ‖ ^ 2) / 2)
  positivity

/-- The energies of the pieces of the test add up to at most the energy of the test. -/
private lemma sum_gE_le (A : Mat k m) (t : ℝ) (σ : Measure (Z k m)) [IsFiniteMeasure σ] (r : ℕ)
    (Q : Finset (Ix k m)) (e : Ix k m) :
    ∑ q ∈ Q, gE t ((σ.restrict (cube r (q + e))).map (PA A))
      ((σ.restrict (cube r (q + e))).map (PA A)) ≤ gE t (σ.map (PA A)) (σ.map (PA A)) := by
  rw [gE_full]
  calc ∑ q ∈ Q, gE t ((σ.restrict (cube r (q + e))).map (PA A))
        ((σ.restrict (cube r (q + e))).map (PA A))
      = ∑ q ∈ Q, ∫ p in cube r (q + e) ×ˢ cube r (q + e), gk A t p ∂(σ.prod σ) :=
        Finset.sum_congr rfl fun q _ => gE_restrict A t σ σ _ _
    _ = ∫ p in ⋃ q ∈ Q, cube r (q + e) ×ˢ cube r (q + e), gk A t p ∂(σ.prod σ) :=
        (integral_biUnion_finset Q
          (fun q _ => (measurableSet_cube' r (q + e)).prod (measurableSet_cube' r (q + e)))
          (diag_disj r Q e) (fun q _ => (integrable_gk A t (σ.prod σ)).integrableOn)).symm
    _ ≤ ∫ p, gk A t p ∂(σ.prod σ) :=
        setIntegral_le_integral (integrable_gk A t (σ.prod σ))
          (Eventually.of_forall fun p => (gk_pos A t p).le)

/-- The part of the pairing that comes from adjacent cubes. -/
private noncomputable def nrF (A : Mat k m) (μ σ : Measure (Z k m)) (r : ℕ)
    (Q : Finset (Ix k m)) (t : ℝ) : ℝ :=
  ∑ p ∈ Q ×ˢ adjD k m, J t ((μ.restrict (cube r p.1)).map (PA A))
    ((σ.restrict (cube r (p.1 + p.2))).map (PA A))

private lemma nrF_eq (A : Mat k m) (μ σ : Measure (Z k m)) [IsFiniteMeasure μ]
    [IsFiniteMeasure σ] (r : ℕ) (Q : Finset (Ix k m)) (t : ℝ) :
    nrF A μ σ r Q t = t ^ (-(m : ℝ)) * ∫ p in nearS r Q, gk A t p ∂(μ.prod σ) := by
  unfold nrF nearS J
  rw [← Finset.mul_sum, integral_biUnion_finset (Q ×ˢ adjD k m)
    (fun p _ => (measurableSet_cube' r p.1).prod (measurableSet_cube' r (p.1 + p.2)))
    (pair_disj r _) (fun p _ => (integrable_gk A t (μ.prod σ)).integrableOn)]
  congr 1
  exact Finset.sum_congr rfl fun p _ => gE_restrict A t μ σ _ _

private lemma J_sub_nrF (A : Mat k m) (μ σ : Measure (Z k m)) [IsFiniteMeasure μ]
    [IsFiniteMeasure σ] (r : ℕ) (Q : Finset (Ix k m)) (t : ℝ) :
    J t (μ.map (PA A)) (σ.map (PA A)) - nrF A μ σ r Q t =
      t ^ (-(m : ℝ)) * ∫ p in (nearS r Q)ᶜ, gk A t p ∂(μ.prod σ) := by
  have h := integral_add_compl (measurableSet_nearS r Q) (integrable_gk A t (μ.prod σ))
  rw [nrF_eq]
  unfold J
  rw [gE_full, ← h]
  ring

/-! ### The three estimates -/

private lemma exists_sep {K F : Set (Z k m)} (hK : IsCompact K) (hF : IsCompact F) {A : Mat k m}
    (hFs : F ⊆ sing A K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ w ∈ F, ρ ≤ ‖z - w‖ → δ ≤ ‖PA A z - PA A w‖ := by
  have hN : IsCompact ((K ×ˢ F) ∩ {p : Z k m × Z k m | ρ ≤ ‖p.1 - p.2‖}) :=
    (hK.prod hF).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  rcases Set.eq_empty_or_nonempty
    ((K ×ˢ F) ∩ {p : Z k m × Z k m | ρ ≤ ‖p.1 - p.2‖}) with h | h
  · refine ⟨1, one_pos, fun z hz w hw hzw => ?_⟩
    exact absurd (show (z, w) ∈ (K ×ˢ F) ∩ {p : Z k m × Z k m | ρ ≤ ‖p.1 - p.2‖} from
      ⟨Set.mem_prod.2 ⟨hz, hw⟩, hzw⟩) (Set.eq_empty_iff_forall_notMem.1 h (z, w))
  · obtain ⟨p, hp, hmin⟩ := hN.exists_isMinOn h (continuous_diffPA A).continuousOn
    have hp1 : p.1 ∈ K := (Set.mem_prod.1 hp.1).1
    have hp2 : p.2 ∈ F := (Set.mem_prod.1 hp.1).2
    refine ⟨‖PA A p.1 - PA A p.2‖, ?_, fun z hz w hw hzw =>
      isMinOn_iff.1 hmin (z, w) ⟨Set.mem_prod.2 ⟨hz, hw⟩, hzw⟩⟩
    rw [norm_pos_iff, sub_ne_zero]
    intro he
    have h2 : p.1 = p.2 := (hFs hp2).2 p.1 hp1 he
    have h3 : ρ ≤ ‖p.1 - p.2‖ := hp.2
    rw [h2, sub_self, norm_zero] at h3
    linarith

private lemma sep_bound {K F : Set (Z k m)} {A : Mat k m} {μ σ : Measure (Z k m)}
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] (hμK : μ Kᶜ = 0) (hσ : σ Fᶜ = 0) {r : ℕ}
    {Q : Finset (Ix k m)} (hQ : ∀ z ∈ K, cell r z ∈ Q) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ K, ∀ w ∈ F, (2 : ℝ)⁻¹ ^ r ≤ ‖z - w‖ → δ ≤ ‖PA A z - PA A w‖) (t : ℝ) :
    |∫ p in (nearS r Q)ᶜ, gk A t p ∂(μ.prod σ)| ≤
      Real.exp (-δ ^ 2 / (2 * t ^ 2)) * (μ.prod σ).real univ := by
  have h1 : ∀ᵐ z ∂μ, z ∈ K := by
    rw [ae_iff]
    exact hμK
  have h2 : ∀ᵐ w ∂σ, w ∈ F := by
    rw [ae_iff]
    exact hσ
  have h1' : ∀ᵐ x ∂(μ.prod σ), x.1 ∈ K := Measure.quasiMeasurePreserving_fst.ae h1
  have h2' : ∀ᵐ x ∂(μ.prod σ), x.2 ∈ F := Measure.quasiMeasurePreserving_snd.ae h2
  have hae : ∀ᵐ x ∂(μ.prod σ), x ∈ (nearS r Q)ᶜ →
      ‖gk A t x‖ ≤ Real.exp (-δ ^ 2 / (2 * t ^ 2)) := by
    filter_upwards [h1', h2'] with x hx1 hx2 hx
    have h3 : (2 : ℝ)⁻¹ ^ r ≤ ‖x.1 - x.2‖ := by
      by_contra hc
      exact hx (mem_nearS (hQ _ hx1) (not_le.1 hc))
    have h4 := hsep _ hx1 _ hx2 h3
    rw [Real.norm_of_nonneg (gk_pos A t x).le]
    unfold gk
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    exact neg_le_neg (pow_le_pow_left₀ hδ.le h4 2)
  have h5 := norm_setIntegral_le_of_norm_le_const_ae'
    (measure_lt_top (μ.prod σ) (nearS r Q)ᶜ) hae
  rw [Real.norm_eq_abs] at h5
  exact h5.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (subset_univ _) (measure_ne_top _ _)) (Real.exp_pos _).le)

private lemma prod_near_le {μ σ : Measure (Z k m)} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {d Cμ : ℝ} (hμ : Frost μ d Cμ) {ρ : ℝ} (hρ : 0 < ρ) :
    (μ.prod σ).real {p : Z k m × Z k m | ‖p.1 - p.2‖ ≤ ρ} ≤ |Cμ| * ρ ^ d * σ.real univ := by
  have hm : MeasurableSet {p : Z k m × Z k m | ‖p.1 - p.2‖ ≤ ρ} :=
    (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
  have hρd : 0 ≤ ρ ^ d := Real.rpow_nonneg hρ.le _
  have h0 : 0 ≤ |Cμ| * ρ ^ d := mul_nonneg (abs_nonneg _) hρd
  have h1 : (μ.prod σ) {p : Z k m × Z k m | ‖p.1 - p.2‖ ≤ ρ} ≤
      ENNReal.ofReal (|Cμ| * ρ ^ d) * σ univ := by
    rw [Measure.prod_apply_symm hm, ← lintegral_const]
    refine lintegral_mono fun w => ?_
    refine le_trans (measure_mono fun z hz => ?_) ((hμ w ρ hρ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self Cμ) hρd)))
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top σ univ)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h0] at h2
  exact h2

private lemma near_bound {A : Mat k m} {μ σ : Measure (Z k m)} [IsFiniteMeasure μ]
    [IsFiniteMeasure σ] {d Cμ : ℝ} (hμ : Frost μ d Cμ) (r : ℕ) (Q : Finset (Ix k m)) {t : ℝ}
    (ht : 0 < t) :
    |nrF A μ σ r Q t| ≤ t ^ (-(m : ℝ)) *
      (|Cμ| * ((2 * ((k : ℝ) + m + 1)) * (2 : ℝ)⁻¹ ^ r) ^ d * σ.real univ) := by
  have hR : (0 : ℝ) < (2 * ((k : ℝ) + m + 1)) * (2 : ℝ)⁻¹ ^ r := by positivity
  have ht' : 0 ≤ t ^ (-(m : ℝ)) := Real.rpow_nonneg ht.le _
  rw [nrF_eq, abs_mul, abs_of_nonneg ht']
  refine mul_le_mul_of_nonneg_left ?_ ht'
  have h1 := norm_setIntegral_le_of_norm_le_const (f := gk A t)
    (measure_lt_top (μ.prod σ) (nearS r Q)) (fun x _ => norm_gk_le A t x)
  rw [Real.norm_eq_abs, one_mul] at h1
  refine h1.trans (le_trans ?_ (prod_near_le (σ := σ) hμ hR))
  exact measureReal_mono (fun x hx => nearS_dist hx) (measure_ne_top _ _)

private lemma source_sum {M : ℕ} {μ : Measure (Z k m)} {d : ℝ} {A : Mat k m}
    (hA : GoodSource M μ d A) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ CA : ℝ, 0 ≤ CA ∧ ∀ i r : ℕ, r ≤ i → ∀ Q : Finset (Ix k m),
      ∑ q ∈ Q, SE M ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube r q)).map (PA A)) ≤
        CA * (2 : ℝ) ^ (-(i : ℝ) * (d - m - ε')) := by
  obtain ⟨C, hC⟩ := hA ε' hε'
  refine ⟨|C|, abs_nonneg C, fun i r hri Q => ?_⟩
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(i : ℝ) * (d - m - ε')) := Real.rpow_nonneg (by norm_num) _
  have h : ∑ q ∈ Q, ENNReal.ofReal (SE M ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube r q)).map (PA A))) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(i : ℝ) * (d - m - ε'))) :=
    le_trans (ENNReal.sum_le_tsum Q) (hC i r hri)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => SE_nonneg' _ _ _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg C) h2)).1
    (h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) h2)))

private lemma nr_dop {M : ℕ} {CD : ℝ} (hCD0 : 0 ≤ CD)
    (hCD : ∀ (α β : Measure (E m)) [IsFiniteMeasure α] [IsFiniteMeasure β] (i : ℕ),
      |dop M (fun l ↦ J ((2 : ℝ)⁻¹ ^ l) α β) i| ≤
        CD * √(SE M ((2 : ℝ)⁻¹ ^ i) α) *
          √(((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ i) β β))
    (A : Mat k m) (μ σ : Measure (Z k m)) [IsFiniteMeasure μ] [IsFiniteMeasure σ] (r i : ℕ)
    (Q : Finset (Ix k m)) {X Y : ℝ}
    (hX : ∑ q ∈ Q, SE M ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube r q)).map (PA A)) ≤ X)
    (hY : ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) *
      gE ((2 : ℝ)⁻¹ ^ i) (σ.map (PA A)) (σ.map (PA A)) ≤ Y) :
    |dop M (fun l => nrF A μ σ r Q ((2 : ℝ)⁻¹ ^ l)) i| ≤
      CD * (√(((adjD k m).card : ℝ) * X) * √(((adjD k m).card : ℝ) * Y)) := by
  have ht : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) := Real.rpow_nonneg (by positivity) _
  have h1 : dop M (fun l => nrF A μ σ r Q ((2 : ℝ)⁻¹ ^ l)) i =
      ∑ p ∈ Q ×ˢ adjD k m, dop M (fun l => J ((2 : ℝ)⁻¹ ^ l)
        ((μ.restrict (cube r p.1)).map (PA A))
        ((σ.restrict (cube r (p.1 + p.2))).map (PA A))) i :=
    dop_sum M (Q ×ˢ adjD k m) (fun p l => J ((2 : ℝ)⁻¹ ^ l)
        ((μ.restrict (cube r p.1)).map (PA A))
        ((σ.restrict (cube r (p.1 + p.2))).map (PA A))) i
  have h2 : ∀ p : Ix k m × Ix k m, |dop M (fun l => J ((2 : ℝ)⁻¹ ^ l)
        ((μ.restrict (cube r p.1)).map (PA A))
        ((σ.restrict (cube r (p.1 + p.2))).map (PA A))) i| ≤
      CD * (√(SE M ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube r p.1)).map (PA A))) *
        √(((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ i)
          ((σ.restrict (cube r (p.1 + p.2))).map (PA A))
          ((σ.restrict (cube r (p.1 + p.2))).map (PA A)))) := by
    intro p
    haveI := Measure.isFiniteMeasure_map (μ.restrict (cube r p.1)) (PA A)
    haveI := Measure.isFiniteMeasure_map (σ.restrict (cube r (p.1 + p.2))) (PA A)
    exact (hCD _ _ i).trans_eq (mul_assoc _ _ _)
  have h3 := cs_sum Q (adjD k m)
    (fun q => SE M ((2 : ℝ)⁻¹ ^ i) ((μ.restrict (cube r q)).map (PA A)))
    (fun q => ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ i)
      ((σ.restrict (cube r q)).map (PA A)) ((σ.restrict (cube r q)).map (PA A)))
    (fun q => SE_nonneg' _ _ _) (fun q => mul_nonneg ht (gE_nonneg' _ _ _)) hX
    (Y := Y) (fun e _ => by
      show ∑ q ∈ Q, ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ i)
        ((σ.restrict (cube r (q + e))).map (PA A))
        ((σ.restrict (cube r (q + e))).map (PA A)) ≤ Y
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_gE_le A _ σ r Q e) ht).trans hY)
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => h2 p).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h3 hCD0

private lemma test_bound {ν : Measure (E m)} {β Cβ : ℝ}
    (hβ : ∀ t : ℝ, 0 < t → t ≤ 1 → gE t ν ν ≤ Cβ * t ^ β) (i : ℕ) :
    ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ i) ν ν ≤
      |Cβ| * (2 : ℝ) ^ (-(i : ℝ) * (β - m)) := by
  have ht0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := by positivity
  have ht1 : (2 : ℝ)⁻¹ ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) := Real.rpow_nonneg ht0.le _
  have hq : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ i) ^ β := Real.rpow_nonneg ht0.le _
  have he : ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * ((2 : ℝ)⁻¹ ^ i) ^ β =
      (2 : ℝ) ^ (-(i : ℝ) * (β - m)) := by
    rw [← Real.rpow_add ht0, inv_two_pow_rpow]
    congr 1
    ring
  calc ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * gE ((2 : ℝ)⁻¹ ^ i) ν ν
      ≤ ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * (|Cβ| * ((2 : ℝ)⁻¹ ^ i) ^ β) :=
        mul_le_mul_of_nonneg_left ((hβ _ ht0 ht1).trans
          (mul_le_mul_of_nonneg_right (le_abs_self Cβ) hq)) hp
    _ = |Cβ| * (((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) * ((2 : ℝ)⁻¹ ^ i) ^ β) := mul_left_comm _ _ _
    _ = |Cβ| * (2 : ℝ) ^ (-(i : ℝ) * (β - m)) := by rw [he]

/-- The form of **Lemma 2.1** that the proofs use: the Gaussian pairing, at dyadic scales, of the projected
source with a projected test on a singleton section, for a given correlation exponent `β` of the test. -/
theorem pairing_bound (hk : 1 ≤ k) (hm : 1 ≤ m) {K : Set (Z k m)} (hK : IsCompact K)
    {μ : Measure (Z k m)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) {d Cμ : ℝ} (hd : (m : ℝ) < d)
    (hdn : d ≤ k + m) (hμ : Frost μ d Cμ) {M : ℕ} (hM : k + m ≤ M) {A : Mat k m}
    (hA : GoodSource M μ d A) {σ : Measure (Z k m)} [IsFiniteMeasure σ] {F : Set (Z k m)}
    (hF : IsCompact F) (hFs : F ⊆ sing A K) (hσ : σ Fᶜ = 0) {β Cβ : ℝ} (hβ0 : 0 ≤ β) (hβm : β ≤ m)
    (hβ : ∀ t : ℝ, 0 < t → t ≤ 1 → gE t (σ.map (PA A)) (σ.map (PA A)) ≤ Cβ * t ^ β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ i : ℕ, J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (σ.map (PA A)) ≤
      C * (2 : ℝ) ^ (-(i : ℝ) * ((d + β - 2 * m) / 2 - ε)) := by
  obtain ⟨CD, hCD0, hCD⟩ := dop_J_le m M
  obtain ⟨ε', hε'0, hε'le, hnat⟩ := exists_eps ((d + β - 2 * m) / 2) hε
  obtain ⟨CA, hCA0, hCA⟩ := source_sum hA hε'0
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ((d + β - 2 * m) / 2 - ε') / 2 := ⟨_, rfl⟩
  have hnat' : ∀ j : ℕ, b ≠ j := by
    intro j
    rw [hb]
    exact hnat j
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM' : (k : ℝ) + m ≤ M := by exact_mod_cast hM
  have hbM : b < M := by linarith
  have h2b : 2 * b = (d + β - 2 * m) / 2 - ε' := by rw [hb]; ring
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((adjD k m).card : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * ((k : ℝ) + m + 1) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = CD * (n * √(CA * |Cβ|)) := ⟨_, rfl⟩
  have hC20 : 0 ≤ C2 := by
    rw [hC2]
    exact mul_nonneg hCD0 (mul_nonneg hn0 (Real.sqrt_nonneg _))
  obtain ⟨C3, hC3⟩ : ∃ C3 : ℝ, C3 =
    (2 : ℝ) ^ ((M : ℝ) * m) * (|Cμ| * R ^ d * σ.real univ) := ⟨_, rfl⟩
  have hC30 : 0 ≤ C3 := by
    rw [hC3]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hR0.le _)) measureReal_nonneg)
  have key := seq_bound M b (C2 + C3) hnat' hbM
    (fun i => J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (σ.map (PA A))) (fun r => by
      obtain ⟨Q, hQ⟩ := exists_cells hK r
      obtain ⟨δ, hδ, hsep⟩ := exists_sep hK hF hFs
        (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ r)
      refine ⟨fun i => nrF A μ σ r Q ((2 : ℝ)⁻¹ ^ i),
        fun i => J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (σ.map (PA A)) -
          nrF A μ σ r Q ((2 : ℝ)⁻¹ ^ i),
        fun i => (add_sub_cancel _ _).symm, ?_, ?_, ?_⟩
      · intro N
        refine tail_tendsto (m := m) (C := (μ.prod σ).real univ) hδ measureReal_nonneg
          (fun i => ?_) N
        have hp : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ i) ^ (-(m : ℝ)) :=
          Real.rpow_nonneg (by positivity) _
        show |J ((2 : ℝ)⁻¹ ^ i) (μ.map (PA A)) (σ.map (PA A)) -
          nrF A μ σ r Q ((2 : ℝ)⁻¹ ^ i)| ≤ _
        rw [J_sub_nrF, abs_mul, abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_left (sep_bound hμK hσ hQ hδ hsep _) hp
      · intro i hri
        have hs : (0 : ℝ) ≤ (2 : ℝ) ^ (-(i : ℝ) * (2 * b)) := Real.rpow_nonneg (by norm_num) _
        have h1 := nr_dop hCD0 hCD A μ σ r i Q (hCA i r hri Q) (test_bound hβ i)
        rw [← hn] at h1
        have h2 := sqrt_arith i (n := n) (a := CA) (b := |Cβ|) (u := d - m - ε') (v := β - m)
          (w := 2 * b) hn0 hCA0 (abs_nonneg _) (by rw [h2b]; linarith)
        rw [four_rpow]
        calc |dop M (fun i => nrF A μ σ r Q ((2 : ℝ)⁻¹ ^ i)) i|
            ≤ CD * ((n * √(CA * |Cβ|)) * (2 : ℝ) ^ (-(i : ℝ) * (2 * b))) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 hCD0)
          _ = C2 * (2 : ℝ) ^ (-(i : ℝ) * (2 * b)) := by rw [hC2, mul_assoc CD]
          _ ≤ (C2 + C3) * (2 : ℝ) ^ (-(i : ℝ) * (2 * b)) :=
              mul_le_mul_of_nonneg_right (by linarith) hs
      · intro i _ hi
        have hs : (0 : ℝ) ≤ (2 : ℝ) ^ (-(r : ℝ) * (2 * b)) := Real.rpow_nonneg (by norm_num) _
        have h1 := near_bound (A := A) (σ := σ) hμ r Q
          (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i)
        rw [← hR] at h1
        have h2 := near_arith (m := m) hi (d := d) (w := 2 * b) (R := R) (a := |Cμ|)
          (s := σ.real univ) (by rw [h2b]; linarith) hR0 (abs_nonneg _) measureReal_nonneg
        rw [← hC3] at h2
        rw [four_rpow]
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (by linarith) hs))
  obtain ⟨C', hC'⟩ := key
  refine ⟨|C'|, fun i => ?_⟩
  have hs : (0 : ℝ) ≤ (2 : ℝ) ^ (-(i : ℝ) * (2 * b)) := Real.rpow_nonneg (by norm_num) _
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 := hC' i
  rw [four_rpow] at h1
  have h3 : (d + β - 2 * m) / 2 - ε ≤ 2 * b := by rw [h2b]; linarith
  refine (le_abs_self _).trans (h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C') hs).trans
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C'))))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by nlinarith [mul_le_mul_of_nonneg_left h3 hi])

end KPlane
