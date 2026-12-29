-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Chart

/-!
# A lemma on dyadic sequences

This replaces the subtraction of Taylor polynomials.
-/

@[expose] public section

namespace KPlane

private lemma sb_abs_add (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self x, neg_abs_le x, le_abs_self y, neg_abs_le y]

private lemma sb_abs_sub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self x, neg_abs_le x, le_abs_self y, neg_abs_le y]

private lemma sb_succ (j : ℕ) (b : ℕ → ℝ) (i : ℕ) :
    dop (j + 1) b i = dop j b (i + 1) - (4 : ℝ)⁻¹ ^ j * dop j b i := rfl

private lemma sb_add (b c : ℕ → ℝ) (j : ℕ) :
    ∀ i, dop j (fun i ↦ b i + c i) i = dop j b i + dop j c i := by
  induction j with
  | zero => intro i; rfl
  | succ j ih => intro i; rw [sb_succ, sb_succ, sb_succ, ih, ih]; ring

private lemma sb_u_pos (j : ℕ) : 0 < (4 : ℝ)⁻¹ ^ j := by positivity

private lemma sb_u_le (j : ℕ) : (4 : ℝ)⁻¹ ^ j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- One difference step, in absolute value. -/
private lemma sb_step (j : ℕ) (b : ℕ → ℝ) (i : ℕ) :
    |dop (j + 1) b i| ≤ |dop j b (i + 1)| + |dop j b i| := by
  rw [sb_succ]
  have h1 := sb_abs_sub (dop j b (i + 1)) ((4 : ℝ)⁻¹ ^ j * dop j b i)
  have h2 : |(4 : ℝ)⁻¹ ^ j * dop j b i| ≤ |dop j b i| := by
    rw [abs_mul, abs_of_pos (sb_u_pos j)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sb_u_le j)
  linarith

private lemma sb_near (b : ℕ → ℝ) (D : ℝ) (j : ℕ) :
    ∀ i, (∀ l, l ≤ j → |b (i + l)| ≤ D) → |dop j b i| ≤ 2 ^ j * D := by
  induction j with
  | zero => intro i h; simpa [dop] using h 0 le_rfl
  | succ j ih =>
    intro i h
    have h1 := ih i (fun l hl ↦ h l (by omega))
    have h2 := ih (i + 1) (fun l hl ↦ by
      have := h (l + 1) (by omega)
      rwa [show i + (l + 1) = i + 1 + l by omega] at this)
    have h3 := sb_step j b i
    rw [pow_succ]
    linarith

private lemma sb_geom (b : ℕ → ℝ) (K s : ℝ) (h : ∀ i, |b i| ≤ K * s ^ i) (j : ℕ) :
    ∀ i, |dop j b i| ≤ K * (s + 1) ^ j * s ^ i := by
  induction j with
  | zero => intro i; simpa [dop] using h i
  | succ j ih =>
    intro i
    have h1 := ih i
    have h2 := ih (i + 1)
    have h3 := sb_step j b i
    calc |dop (j + 1) b i| ≤ K * (s + 1) ^ j * s ^ (i + 1) + K * (s + 1) ^ j * s ^ i := by linarith
      _ = K * (s + 1) ^ (j + 1) * s ^ i := by ring

/-- Forward solution of `x (n+1) = u * x n + y n`. -/
private lemma sb_fwd (q u v : ℝ) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) (hvu : v < u)
    (hqu : q ≠ u) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : ℕ → ℝ) (E : ℝ), 0 ≤ E → |x 0| ≤ E →
      (∀ n, |x (n + 1) - u * x n| ≤ E * (q ^ n + v ^ n)) →
      ∀ n, |x n| ≤ B * E * (q ^ n + u ^ n) := by
  have hqu' : q - u ≠ 0 := sub_ne_zero.2 hqu
  have hvu' : v - u ≠ 0 := sub_ne_zero.2 hvu.ne
  obtain ⟨α, hα⟩ : ∃ α, α * (q - u) = 1 := ⟨(q - u)⁻¹, inv_mul_cancel₀ hqu'⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ * (v - u) = 1 := ⟨(v - u)⁻¹, inv_mul_cancel₀ hvu'⟩
  refine ⟨1 + 2 * |α| + 2 * |γ|, by positivity, fun x E hE h0 hx ↦ ?_⟩
  have key : ∀ n, |x n| ≤ E * (α * q ^ n + γ * v ^ n + (1 + |α| + |γ|) * u ^ n) := by
    intro n
    induction n with
    | zero =>
      have h1 := neg_abs_le α
      have h2 := neg_abs_le γ
      have : E * 1 ≤ E * (α * q ^ 0 + γ * v ^ 0 + (1 + |α| + |γ|) * u ^ 0) := by
        apply mul_le_mul_of_nonneg_left _ hE
        simp only [pow_zero, mul_one]
        linarith
      linarith
    | succ n ih =>
      have h1 : |x (n + 1)| ≤ |x (n + 1) - u * x n| + |u * x n| := by
        have := sb_abs_add (x (n + 1) - u * x n) (u * x n)
        rwa [sub_add_cancel] at this
      have h2 : |u * x n| ≤ u * (E * (α * q ^ n + γ * v ^ n + (1 + |α| + |γ|) * u ^ n)) := by
        rw [abs_mul, abs_of_pos hu]
        exact mul_le_mul_of_nonneg_left ih hu.le
      have h3 : E * (α * q ^ (n + 1) + γ * v ^ (n + 1) + (1 + |α| + |γ|) * u ^ (n + 1)) =
          E * (q ^ n + v ^ n) +
            u * (E * (α * q ^ n + γ * v ^ n + (1 + |α| + |γ|) * u ^ n)) := by
        linear_combination E * q ^ n * hα + E * v ^ n * hγ
      have h4 := hx n
      linarith
  intro n
  have hqn : 0 < q ^ n := pow_pos hq n
  have hun : 0 < u ^ n := pow_pos hu n
  have hvn : v ^ n ≤ u ^ n := pow_le_pow_left₀ hv.le hvu.le n
  have a1 : α * q ^ n ≤ |α| * q ^ n := mul_le_mul_of_nonneg_right (le_abs_self α) hqn.le
  have a2 : γ * v ^ n ≤ |γ| * v ^ n :=
    mul_le_mul_of_nonneg_right (le_abs_self γ) (pow_pos hv n).le
  have a3 : |γ| * v ^ n ≤ |γ| * u ^ n := mul_le_mul_of_nonneg_left hvn (abs_nonneg γ)
  have a4 : 0 ≤ |α| * q ^ n := mul_nonneg (abs_nonneg _) hqn.le
  have a5 : 0 ≤ |α| * u ^ n := mul_nonneg (abs_nonneg _) hun.le
  have a6 : 0 ≤ |γ| * q ^ n := mul_nonneg (abs_nonneg _) hqn.le
  have a7 : 0 ≤ |γ| * u ^ n := mul_nonneg (abs_nonneg _) hun.le
  calc |x n| ≤ E * (α * q ^ n + γ * v ^ n + (1 + |α| + |γ|) * u ^ n) := key n
    _ ≤ E * ((1 + 2 * |α| + 2 * |γ|) * (q ^ n + u ^ n)) := by
        apply mul_le_mul_of_nonneg_left _ hE
        nlinarith
    _ = (1 + 2 * |α| + 2 * |γ|) * E * (q ^ n + u ^ n) := by ring

/-- Backward solution of `x (n+1) = u * x n + y n`. -/
private lemma sb_bwd (q u E : ℝ) (hq : 0 < q) (hu : 0 < u) (hqu : q < u) (hE : 0 ≤ E)
    (x : ℕ → ℝ) (hx : ∀ n, |x (n + 1) - u * x n| ≤ E * q ^ n)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ i, ∃ n, |x (i + n)| ≤ ε * u ^ (i + n)) :
    ∀ i, |x i| ≤ E / (u - q) * q ^ i := by
  have hd : 0 < u - q := sub_pos.2 hqu
  obtain ⟨w, hw⟩ : ∃ w, w = E / (u - q) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ div_nonneg hE hd.le
  have hwE : w * (u - q) = E := by rw [hw, div_mul_cancel₀ _ hd.ne']
  rw [← hw]
  have key : ∀ i n, u ^ n * (|x i| - w * q ^ i) ≤ |x (i + n)| - w * q ^ (i + n) := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : u * |x (i + n)| ≤ |x (i + n + 1)| + E * q ^ (i + n) := by
        have h2 := sb_abs_sub (x (i + n + 1)) (x (i + n + 1) - u * x (i + n))
        rw [sub_sub_cancel, abs_mul, abs_of_pos hu] at h2
        have := hx (i + n)
        linarith
      have h3 := mul_le_mul_of_nonneg_left ih hu.le
      have h4 : u * (w * q ^ (i + n)) = E * q ^ (i + n) + w * q ^ (i + n + 1) := by
        rw [← hwE]; ring
      calc u ^ (n + 1) * (|x i| - w * q ^ i) = u * (u ^ n * (|x i| - w * q ^ i)) := by ring
        _ ≤ u * (|x (i + n)| - w * q ^ (i + n)) := h3
        _ = u * |x (i + n)| - u * (w * q ^ (i + n)) := by ring
        _ ≤ |x (i + (n + 1))| - w * q ^ (i + (n + 1)) := by
            rw [h4, ← add_assoc]; linarith
  intro i
  apply le_of_forall_pos_le_add
  intro ε hε
  have hui : 0 < u ^ i := pow_pos hu i
  obtain ⟨n, hn⟩ := hv (ε / u ^ i) (div_pos hε hui) i
  have h1 := key i n
  have h2 : ε / u ^ i * u ^ (i + n) = u ^ n * ε := by
    rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ hui.ne', mul_comm]
  rw [h2] at hn
  have h3 : 0 ≤ w * q ^ (i + n) := mul_nonneg hw0 (pow_pos hq _).le
  have h4 : u ^ n * (|x i| - w * q ^ i) ≤ u ^ n * ε := by linarith
  have h5 := le_of_mul_le_mul_left h4 (pow_pos hu n)
  linarith

private lemma sb_u_succ (j : ℕ) : (4 : ℝ)⁻¹ ^ (j + 1) < (4 : ℝ)⁻¹ ^ j := by
  have := sb_u_pos j
  rw [pow_succ]
  linarith

/-- Step 1: the near parts, uniformly in the starting scale. -/
private lemma sb_one (M : ℕ) (q : ℝ) (hq : 0 < q) (hqj : ∀ j : ℕ, q ≠ (4 : ℝ)⁻¹ ^ j) (k : ℕ) :
    ∀ j, j + k = M → ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : ℕ → ℝ) (D : ℝ) (r : ℕ), 0 ≤ D →
      (∀ n, |dop M b (r + n)| ≤ D * q ^ n) → (∀ n, n ≤ M → |b (r + n)| ≤ D) →
      ∀ n, |dop j b (r + n)| ≤ A * D * (q ^ n + ((4 : ℝ)⁻¹ ^ j) ^ n) := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = M := by omega
    refine ⟨1, zero_le_one, fun b D r hD h1 _ n ↦ (h1 n).trans ?_⟩
    have : 0 ≤ D * ((4 : ℝ)⁻¹ ^ j) ^ n := mul_nonneg hD (pow_pos (sb_u_pos j) n).le
    linarith
  | succ k ih =>
    intro j hj
    obtain ⟨A, hA, h⟩ := ih (j + 1) (by omega)
    obtain ⟨B, hB, hf⟩ := sb_fwd q ((4 : ℝ)⁻¹ ^ j) ((4 : ℝ)⁻¹ ^ (j + 1)) hq (sb_u_pos _)
      (sb_u_pos _) (sb_u_succ j) (hqj j)
    refine ⟨B * (A + 2 ^ j), by positivity, fun b D r hD h1 h2 n ↦ ?_⟩
    have hAD : 0 ≤ A * D := mul_nonneg hA hD
    have h2D : 0 ≤ 2 ^ j * D := by positivity
    have := hf (fun n ↦ dop j b (r + n)) ((A + 2 ^ j) * D) (by positivity) (by
        have := sb_near b D j r (fun l hl ↦ h2 l (by omega))
        simp only [add_zero]
        linarith) (fun n ↦ by
        have h3 := h b D r hD h1 h2 n
        rw [sb_succ] at h3
        have h4 : 0 ≤ 2 ^ j * D * (q ^ n + ((4 : ℝ)⁻¹ ^ (j + 1)) ^ n) := by positivity
        simp only [← add_assoc]
        linarith) n
    calc |dop j b (r + n)| ≤ _ := this
      _ = _ := by ring

/-- The lemma with `q = 4^{-β}`, free of real powers and limits. -/
private lemma sb_core (M : ℕ) (q C : ℝ) (hq : 0 < q) (hC : 0 ≤ C)
    (hqj : ∀ j : ℕ, q ≠ (4 : ℝ)⁻¹ ^ j) (hqM : (4 : ℝ)⁻¹ ^ M < q) (a : ℕ → ℝ)
    (h : ∀ r : ℕ, ∃ nr sp : ℕ → ℝ, (∀ i, a i = nr i + sp i) ∧
      (∀ N : ℕ, ∃ K : ℝ, ∀ i, |sp i| ≤ K * ((4 : ℝ)⁻¹ ^ N) ^ i) ∧
      (∀ i, r ≤ i → |dop M nr i| ≤ C * q ^ i) ∧
      (∀ i, r ≤ i → i ≤ r + M → |nr i| ≤ C * q ^ r)) (k : ℕ) :
    ∀ j, j + k = M → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ i, |dop j a i| ≤ C' * q ^ i := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = M := by omega
    obtain ⟨nr, sp, h1, h2, h3, -⟩ := h 0
    obtain ⟨K, hK⟩ := h2 j
    have hK0 : 0 ≤ K := by
      have := (abs_nonneg _).trans (hK 0)
      simpa using this
    have hu := sb_u_pos j
    refine ⟨C + K * ((4 : ℝ)⁻¹ ^ j + 1) ^ j, by positivity, fun i ↦ ?_⟩
    have ha : a = fun i ↦ nr i + sp i := funext h1
    rw [ha, sb_add]
    have e1 := sb_abs_add (dop j nr i) (dop j sp i)
    have e2 := h3 i (Nat.zero_le i)
    have e3 := sb_geom sp K _ hK j i
    have e4 : K * ((4 : ℝ)⁻¹ ^ j + 1) ^ j * ((4 : ℝ)⁻¹ ^ j) ^ i ≤
        K * ((4 : ℝ)⁻¹ ^ j + 1) ^ j * q ^ i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hqM.le i) (by positivity)
    linarith
  | succ k ih =>
    intro j hj
    obtain ⟨C', hC', hj1⟩ := ih (j + 1) (by omega)
    have hu := sb_u_pos j
    rcases lt_or_gt_of_ne (hqj j) with hlt | hgt
    · refine ⟨C' / ((4 : ℝ)⁻¹ ^ j - q), div_nonneg hC' (sub_pos.2 hlt).le, ?_⟩
      apply sb_bwd q _ C' hq hu hlt hC' (dop j a) hj1
      intro ε hε i
      obtain ⟨A, hA, hone⟩ := sb_one M q hq hqj (k + 1) j hj
      obtain ⟨u, hudef⟩ : ∃ u, u = (4 : ℝ)⁻¹ ^ j := ⟨_, rfl⟩
      rw [← hudef] at hu hlt hone ⊢
      -- choose the starting scale
      have hρ1 : q / u < 1 := (div_lt_one hu).2 hlt
      have hρ0 : 0 < q / u := div_pos hq hu
      obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one
        (show 0 < ε / 2 / (2 * A * C + 1) by positivity) hρ1
      have hr' : 2 * A * C * q ^ r ≤ ε / 2 * u ^ r := by
        rw [lt_div_iff₀ (by positivity), div_pow, div_mul_eq_mul_div,
          div_lt_iff₀ (pow_pos hu r)] at hr
        have := pow_pos hq r
        linarith
      obtain ⟨nr, sp, h1, h2, h3, h4⟩ := h r
      obtain ⟨K, hK⟩ := h2 (j + 1)
      have hK0 : 0 ≤ K := by
        have := (abs_nonneg _).trans (hK 0)
        simpa using this
      have hs : (4 : ℝ)⁻¹ ^ (j + 1) = 4⁻¹ * u := by rw [hudef, pow_succ]; ring
      have hK' := sb_geom sp K _ hK j
      rw [hs] at hK'
      obtain ⟨L, hL⟩ : ∃ L, L = K * (4⁻¹ * u + 1) ^ j := ⟨_, rfl⟩
      have hL0 : 0 ≤ L := by rw [hL]; positivity
      rw [← hL] at hK'
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
        (show 0 < ε / 2 / (L + 1) by positivity) (show (4 : ℝ)⁻¹ < 1 by norm_num)
      refine ⟨r + n, ?_⟩
      have hm : i + (r + n) = r + (i + n) := by omega
      have hu1 : 0 < u ^ (i + (r + n)) := pow_pos hu _
      have e1 : |dop j sp (i + (r + n))| ≤ ε / 2 * u ^ (i + (r + n)) := by
        refine (hK' _).trans ?_
        rw [mul_pow, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hu1.le
        have f1 : (4 : ℝ)⁻¹ ^ (i + (r + n)) ≤ (4 : ℝ)⁻¹ ^ n :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have f2 := mul_le_mul_of_nonneg_left f1 hL0
        rw [lt_div_iff₀ (by positivity)] at hn
        have f3 : 0 < (4 : ℝ)⁻¹ ^ n := by positivity
        linarith
      have e2 : |dop j nr (i + (r + n))| ≤ ε / 2 * u ^ (i + (r + n)) := by
        rw [hm]
        have hD : 0 ≤ C * q ^ r := by positivity
        refine (hone nr (C * q ^ r) r hD (fun l ↦ ?_) (fun l hl ↦ ?_) (i + n)).trans ?_
        · rw [mul_assoc, ← pow_add]
          exact h3 _ (Nat.le_add_right r l)
        · exact h4 _ (Nat.le_add_right r l) (by omega)
        · have g1 : q ^ (i + n) ≤ u ^ (i + n) := pow_le_pow_left₀ hq.le hlt.le _
          have g2 : 0 < u ^ (i + n) := pow_pos hu _
          calc A * (C * q ^ r) * (q ^ (i + n) + u ^ (i + n))
              ≤ A * (C * q ^ r) * (u ^ (i + n) + u ^ (i + n)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 2 * A * C * q ^ r * u ^ (i + n) := by ring
            _ ≤ ε / 2 * u ^ r * u ^ (i + n) := mul_le_mul_of_nonneg_right hr' g2.le
            _ = ε / 2 * u ^ (r + (i + n)) := by rw [pow_add u r]; ring
      have ha : a = fun i ↦ nr i + sp i := funext h1
      rw [ha, sb_add]
      have e3 := sb_abs_add (dop j nr (i + (r + n))) (dop j sp (i + (r + n)))
      linarith
    · obtain ⟨B, hB, hf⟩ := sb_fwd q ((4 : ℝ)⁻¹ ^ j) ((4 : ℝ)⁻¹ ^ (j + 1)) hq hu
        (sb_u_pos _) (sb_u_succ j) (hqj j)
      refine ⟨2 * (B * (C' + |dop j a 0|)), by positivity, fun i ↦ ?_⟩
      have h0 := abs_nonneg (dop j a 0)
      have h1 := hf (dop j a) (C' + |dop j a 0|) (by positivity) (by linarith) (fun n ↦ by
        have e1 := hj1 n
        rw [sb_succ] at e1
        have e2 : 0 ≤ |dop j a 0| * q ^ n := by positivity
        have e3 : 0 ≤ (C' + |dop j a 0|) * ((4 : ℝ)⁻¹ ^ (j + 1)) ^ n := by positivity
        linarith) i
      have h2 : ((4 : ℝ)⁻¹ ^ j) ^ i ≤ q ^ i := pow_le_pow_left₀ hu.le hgt.le i
      have h3 : 0 ≤ B * (C' + |dop j a 0|) := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      linarith

/-- A sequence that vanishes to infinite order is bounded by each geometric sequence. -/
private lemma sb_tend (s : ℕ → ℝ) (N : ℕ)
    (h : Filter.Tendsto (fun i : ℕ ↦ (4 : ℝ) ^ (N * i) * s i) Filter.atTop (nhds 0)) :
    ∃ K : ℝ, ∀ i, |s i| ≤ K * ((4 : ℝ)⁻¹ ^ N) ^ i := by
  obtain ⟨K, hK⟩ := (Filter.Tendsto.abs h).bddAbove_range
  refine ⟨K, fun i ↦ ?_⟩
  have h2 : |(4 : ℝ) ^ (N * i) * s i| ≤ K := hK ⟨i, rfl⟩
  have h3 : (0 : ℝ) < ((4 : ℝ)⁻¹ ^ N) ^ i := pow_pos (sb_u_pos N) i
  have h4 : (4 : ℝ) ^ (N * i) * ((4 : ℝ)⁻¹ ^ N) ^ i = 1 := by
    rw [← pow_mul, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have h6 : (0 : ℝ) < (4 : ℝ) ^ (N * i) := by positivity
  have h5 : |s i| = |(4 : ℝ) ^ (N * i) * s i| * ((4 : ℝ)⁻¹ ^ N) ^ i := by
    rw [abs_mul, abs_of_pos h6, mul_right_comm, h4, one_mul]
  rw [h5]
  exact mul_le_mul_of_nonneg_right h2 h3.le

private lemma sb_rpow_mul (β : ℝ) (i : ℕ) :
    (4 : ℝ) ^ (-(i : ℝ) * β) = ((4 : ℝ) ^ (-β)) ^ i := by
  rw [← Real.rpow_natCast ((4 : ℝ) ^ (-β)) i, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  ring

private lemma sb_rpow_nat (j : ℕ) : (4 : ℝ)⁻¹ ^ j = (4 : ℝ) ^ (-(j : ℝ)) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast, inv_pow]

private lemma sb_rpow_lt {x y : ℝ} (h : x < y) : (4 : ℝ) ^ (-y) < (4 : ℝ) ^ (-x) :=
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg h)

private lemma sb_rpow_ne (β : ℝ) (j : ℕ) (h : β ≠ j) : (4 : ℝ) ^ (-β) ≠ (4 : ℝ)⁻¹ ^ j := by
  rw [sb_rpow_nat]
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact (sb_rpow_lt h1).ne'
  · exact (sb_rpow_lt h1).ne

end KPlane

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-- If finite differences of order `M` have size `4^{-iβ}`, and at each starting scale `r` the
sequence splits in a part of size `4^{-rβ}` near `r` and a part that vanishes to infinite order,
then the sequence has size `4^{-iβ}`. -/
theorem seq_bound (M : ℕ) (β C : ℝ) (hβ : ∀ j : ℕ, β ≠ j) (hβM : β < M) (a : ℕ → ℝ)
    (h : ∀ r : ℕ, ∃ nr sp : ℕ → ℝ, (∀ i, a i = nr i + sp i) ∧
      (∀ N : ℕ, Tendsto (fun i : ℕ ↦ (4 : ℝ) ^ (N * i) * sp i) atTop (𝓝 0)) ∧
      (∀ i, r ≤ i → |dop M nr i| ≤ C * (4 : ℝ) ^ (-(i : ℝ) * β)) ∧
      (∀ i, r ≤ i → i ≤ r + M → |nr i| ≤ C * (4 : ℝ) ^ (-(r : ℝ) * β))) :
    ∃ C' : ℝ, ∀ i : ℕ, |a i| ≤ C' * (4 : ℝ) ^ (-(i : ℝ) * β) := by
  have hqM : (4 : ℝ)⁻¹ ^ M < (4 : ℝ) ^ (-β) := by
    rw [sb_rpow_nat]
    exact sb_rpow_lt hβM
  have hC : 0 ≤ C := by
    obtain ⟨nr, sp, -, -, -, h4⟩ := h 0
    have h5 := (abs_nonneg _).trans (h4 0 le_rfl (Nat.zero_le _))
    rw [sb_rpow_mul, pow_zero, mul_one] at h5
    exact h5
  obtain ⟨C', -, hC'⟩ := sb_core M ((4 : ℝ) ^ (-β)) C (Real.rpow_pos_of_pos (by norm_num) _) hC
    (fun j ↦ sb_rpow_ne β j (hβ j)) hqM a (fun r ↦ by
      obtain ⟨nr, sp, h1, h2, h3, h4⟩ := h r
      refine ⟨nr, sp, h1, fun N ↦ sb_tend sp N (h2 N), fun i hi ↦ ?_, fun i hi hi' ↦ ?_⟩
      · rw [← sb_rpow_mul]
        exact h3 i hi
      · rw [← sb_rpow_mul]
        exact h4 i hi hi') M 0 (Nat.zero_add M)
  refine ⟨C', fun i ↦ ?_⟩
  rw [sb_rpow_mul]
  exact hC' i

end KPlane
