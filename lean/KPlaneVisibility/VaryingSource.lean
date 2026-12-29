-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.SourceAE
public import KPlaneVisibility.Pairing
public import KPlaneVisibility.Comparison

/-!
# A source that varies with the scale (Lemma 9.1)

Three-planes in five-dimensional space, `k = 3`, `m = 2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-! ### Real arithmetic -/

private lemma vs_rpow (i : ℕ) (x : ℝ) : ((2 : ℝ)⁻¹ ^ i) ^ x = (2 : ℝ) ^ (-(i : ℝ) * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num)]
  congr 1
  ring

private lemma vs_geom (l : ℕ) (x : ℝ) : (2 : ℝ) ^ (-(l : ℝ) * x) = ((2 : ℝ) ^ (-x)) ^ l := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private lemma vs_two_mul (i : ℕ) : (2 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ i = 1 := by
  rw [← mul_pow]
  norm_num

/-- `2^{5i} r^s = 2^{i(5-s)}` for `r = 2^{-i}`. -/
private lemma vs_pw (i : ℕ) (s : ℝ) :
    ((2 : ℝ) ^ i) ^ 5 * ((2 : ℝ)⁻¹ ^ i) ^ s = (2 : ℝ) ^ ((i : ℝ) * (5 - s)) := by
  rw [vs_rpow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

private lemma vs_half {P : ℝ → Prop} (hne : ∃ a, P a) (h0 : ∀ a, P a → 0 ≤ a) {B : ℝ}
    (hB : ∀ a, P a → a ≤ B) : ∃ a, P a ∧ ∀ b, P b → b ≤ 2 * a := by
  have hbd : BddAbove {a | P a} := ⟨B, fun a ha => hB a ha⟩
  have hne' : ({a | P a} : Set ℝ).Nonempty := hne
  by_cases h : 0 < sSup {a | P a}
  · obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup hne' (half_lt_self h)
    refine ⟨a, ha, fun b hb => ?_⟩
    have h1 : b ≤ sSup {a | P a} := le_csSup hbd hb
    linarith
  · obtain ⟨a, ha⟩ := hne
    refine ⟨a, ha, fun b hb => ?_⟩
    have h1 : b ≤ sSup {a | P a} := le_csSup hbd hb
    have h2 := h0 a ha
    have h3 := not_lt.1 h
    linarith

private lemma vs_icc (i : ℕ) (a : ℝ) {T : ℝ} (hT : (2 : ℝ)⁻¹ ^ i ≤ T) :
    ((Finset.Icc ⌊(2 : ℝ) ^ i * (a - T)⌋ ⌊(2 : ℝ) ^ i * (a + T)⌋).card : ℝ) ≤
      4 * ((2 : ℝ) ^ i * T) := by
  have h1 : 1 ≤ (2 : ℝ) ^ i * T := by
    rw [← vs_two_mul i]
    exact mul_le_mul_of_nonneg_left hT (by positivity)
  have h6 : (2 : ℝ) ^ i * (a - T) = (2 : ℝ) ^ i * a - (2 : ℝ) ^ i * T := by ring
  have h7 : (2 : ℝ) ^ i * (a + T) = (2 : ℝ) ^ i * a + (2 : ℝ) ^ i * T := by ring
  rw [Int.card_Icc, h6, h7]
  clear h6 h7
  generalize (2 : ℝ) ^ i * T = N at h1 ⊢
  generalize (2 : ℝ) ^ i * a = b
  have h2 := Int.floor_le (b + N)
  have h3 := Int.lt_floor_add_one (b - N)
  have h4 : ⌊b - N⌋ ≤ ⌊b + N⌋ := Int.floor_mono (by linarith)
  have h5 : (((⌊b + N⌋ + 1 - ⌊b - N⌋).toNat : ℕ) : ℝ) = ((⌊b + N⌋ + 1 - ⌊b - N⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [h5]
  push_cast
  linarith

/-- Telescoping with a geometric bound. -/
private lemma vs_tel {a : ℕ → ℝ} {q D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i : ℕ)
    (h : ∀ l, i ≤ l → |a (l + 1) - a l| ≤ D * q ^ l) (hlim : Tendsto a atTop (𝓝 0)) :
    a i ≤ D / (1 - q) * q ^ i := by
  have h1q : 0 < 1 - q := by linarith
  have key : ∀ n, a i - D / (1 - q) * q ^ i ≤ a (i + n) - D / (1 - q) * q ^ (i + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (abs_le.1 (h (i + n) (Nat.le_add_right i n))).1
      have h2 : D / (1 - q) * q ^ (i + n) - D / (1 - q) * q ^ (i + n + 1) = D * q ^ (i + n) := by
        have h5 : D / (1 - q) * (1 - q) = D := div_mul_cancel₀ D h1q.ne'
        calc _ = D / (1 - q) * (1 - q) * q ^ (i + n) := by ring
          _ = _ := by rw [h5]
      have h3 : i + (n + 1) = i + n + 1 := rfl
      rw [h3]
      linarith
  have hsh : Tendsto (fun n : ℕ => i + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id
  have l1 : Tendsto (fun n : ℕ => a (i + n)) atTop (𝓝 0) := hlim.comp hsh
  have l2 : Tendsto (fun n : ℕ => q ^ (i + n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp hsh
  have l3 : Tendsto (fun n : ℕ => a (i + n) - D / (1 - q) * q ^ (i + n)) atTop (𝓝 0) := by
    simpa using l1.sub (l2.const_mul (D / (1 - q)))
  have h4 := ge_of_tendsto' l3 key
  linarith

private lemma vs_sqrt {a b x y : ℝ} (ha : 0 ≤ a) :
    √(a * (2 : ℝ) ^ x) * √(b * (2 : ℝ) ^ y) = √(a * b) * (2 : ℝ) ^ ((x + y) / 2) := by
  have h1 : (2 : ℝ) ^ x * (2 : ℝ) ^ y = ((2 : ℝ) ^ ((x + y) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have h2 : a * (2 : ℝ) ^ x * (b * (2 : ℝ) ^ y) = ((2 : ℝ) ^ ((x + y) / 2)) ^ 2 * (a * b) := by
    rw [← h1]
    ring
  rw [← Real.sqrt_mul (mul_nonneg ha (Real.rpow_nonneg (by norm_num) x)), h2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _), mul_comm]

/-- The iteration `β ↦ (β + g) / 2` reaches every exponent below its fixed point. -/
private lemma vs_iter {P : ℝ → Prop} {s ε β β' : ℝ} (h4 : s < 7 / 2) (hε : 0 < ε)
    (hε3 : ε < s - 3) (hβ : 4 - s + ε < β) (hβ2 : β ≤ 2) (hβ' : β' < 2 * s - 5 - 2 * ε) (hP : P β)
    (step : ∀ b, 4 - s + ε < b → b ≤ 2 → P b → P ((b + (2 * s - 5 - 2 * ε)) / 2))
    (mono : ∀ b b', b' ≤ b → P b → P b') : P β' := by
  have hM : 0 < |2 * s - 5 - 2 * ε - β| + 1 := by positivity
  have key : ∀ n : ℕ, ∃ b, 4 - s + ε < b ∧ b ≤ 2 ∧ P b ∧
      2 * s - 5 - 2 * ε - (|2 * s - 5 - 2 * ε - β| + 1) * (1 / 2 : ℝ) ^ n ≤ b := by
    intro n
    induction n with
    | zero =>
      refine ⟨β, hβ, hβ2, hP, ?_⟩
      have := le_abs_self (2 * s - 5 - 2 * ε - β)
      rw [pow_zero]
      linarith
    | succ n ih =>
      obtain ⟨b, h1, h2, h3, h5⟩ := ih
      refine ⟨(b + (2 * s - 5 - 2 * ε)) / 2, by linarith, by linarith, step b h1 h2 h3, ?_⟩
      have h6 : (|2 * s - 5 - 2 * ε - β| + 1) * (1 / 2 : ℝ) ^ (n + 1) =
          ((|2 * s - 5 - 2 * ε - β| + 1) * (1 / 2 : ℝ) ^ n) / 2 := by
        rw [pow_succ]
        ring
      rw [h6]
      linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < (2 * s - 5 - 2 * ε - β') / (|2 * s - 5 - 2 * ε - β| + 1) from
      div_pos (by linarith) hM) (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨b, -, -, h3, h5⟩ := key n
  refine mono b β' ?_ h3
  have h7 := (lt_div_iff₀ hM).1 hn
  linarith

/-- The exponent of the bound of the source at a point of scale `t ≤ r`. -/
private lemma vs_scale {s r t X W : ℝ} (hs : 0 < s) (hs5 : s < 5) (ht : 0 < t) (htr : t ≤ r)
    (hX : 1 ≤ X) (hW : 0 ≤ W) (hWr : W * r ^ (5 - s) ≤ 1) :
    (X * t) ^ s ≤ X ^ 5 * t ^ s ∧ W * (X * t) ^ (5 : ℝ) ≤ X ^ 5 * t ^ s := by
  have hX0 : 0 < X := by linarith
  have e5 : ∀ y : ℝ, y ^ (5 : ℝ) = y ^ 5 := fun y => by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  constructor
  · rw [Real.mul_rpow hX0.le ht.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← e5]
    exact Real.rpow_le_rpow_of_exponent_le hX hs5.le
  · have h1 : t ^ (5 : ℝ) = t ^ (5 - s) * t ^ s := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    have h2 : W * t ^ (5 - s) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htr (by linarith)) hW).trans hWr
    calc W * (X * t) ^ (5 : ℝ) = X ^ 5 * t ^ s * (W * t ^ (5 - s)) := by
          rw [Real.mul_rpow hX0.le ht.le, h1, e5]
          ring
      _ ≤ X ^ 5 * t ^ s * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = X ^ 5 * t ^ s := mul_one _

private lemma vs_summable {c : ℝ} (hc : 0 < c) :
    Summable fun L : ℕ => Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5 := by
  have h := ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 5 hc)).mul_left
    (Real.exp c)
  have e : (fun L : ℕ => Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5) = fun L : ℕ =>
      Real.exp c * (((L + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-c * ((L + 1 : ℕ) : ℝ))) := by
    funext L
    have h1 : -c * (L : ℝ) = c + -c * ((L + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [h1, Real.exp_add]
    push_cast
    ring
  rw [e]
  exact h

/-- The exponential bound on an annulus. -/
private lemma vs_exp_le {c t u : ℝ} (hc : 0 < c) (L : ℕ) (hL : (L : ℝ) ≤ u / t) :
    Real.exp (-c * u ^ 2 / t ^ 2) ≤ Real.exp (-c * L) := by
  refine Real.exp_le_exp.2 ?_
  have h1 : -c * u ^ 2 / t ^ 2 = -c * (u / t) ^ 2 := by
    rw [div_pow]
    ring
  have h2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero L
  have h3 : (L : ℝ) ^ 2 ≤ (u / t) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg L) hL 2
  have h4 : c * L ≤ c * (u / t) ^ 2 := mul_le_mul_of_nonneg_left (h2.trans h3) hc.le
  rw [h1]
  linarith

/-- The exponents of the weighted averages add up. -/
private lemma vs_weight {s ε : ℝ} (hε : 0 < ε) (i n : ℕ) :
    (2 : ℝ) ^ (-((i : ℝ) * (5 - s + ε) - ((i + n : ℕ) : ℝ) * (s - 2 - ε))) *
      (((2 : ℝ)⁻¹ ^ (i + n)) ^ (-((2 : ℕ) : ℝ)) *
        ((2 : ℝ) ^ ((i : ℝ) * (5 - s)) * ((2 : ℝ)⁻¹ ^ (i + n)) ^ s)) ≤
      ((2 : ℝ) ^ (-ε)) ^ i * ((2 : ℝ) ^ (-ε)) ^ n := by
  rw [vs_rpow, vs_rpow, ← vs_geom, ← vs_geom, ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h1 : 0 ≤ (i : ℝ) * ε := by positivity
  push_cast
  linarith

/-! ### Almost everywhere bounds from summable averages -/

private lemma vs_bc {X ι : Type*} [MeasurableSpace X] [Countable ι] {μ : Measure X}
    (G : ι → X → ℝ≥0∞) (hG : ∀ p, Measurable (G p)) {b : ι → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) (h : ∀ p, ∫⁻ x, G p x ∂μ ≤ ENNReal.ofReal (b p)) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, G p x ≤ ENNReal.ofReal C := by
  have h1 : ∫⁻ x, ∑' p, G p x ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun p => (hG p).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
    rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hb]
    exact ENNReal.ofReal_ne_top
  have h2 : Measurable fun x => ∑' p, G p x := Measurable.tsum hG
  filter_upwards [ae_lt_top h2 h1] with x hx
  have hx' : ∑' p, G p x ≠ ⊤ := ne_of_lt hx
  refine ⟨(∑' p, G p x).toReal, ENNReal.toReal_nonneg, fun p => ?_⟩
  rw [ENNReal.ofReal_toReal hx']
  exact ENNReal.le_tsum (f := fun p => G p x) p

/-! ### Cells -/

private abbrev Iy : Type := (Fin 3 → ℤ) × (Fin 2 → ℤ)

private lemma vs_coord {n : ℕ} (v : E n) (j : Fin n) : |v j| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v j

private lemma vs_cc {n : ℕ} (j : Fin n) : Continuous fun v : E n => v j :=
  (continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))

private lemma vs_norm {n : ℕ} (hn : n ≤ 3) (v : E n) {s : ℝ} (hs : 0 ≤ s) (h : ∀ j, |v j| ≤ s) :
    ‖v‖ ≤ 3 * s := by
  have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast hn
  have h1 : ‖v‖ ^ 2 ≤ (3 * s) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j, ‖v j‖ ^ 2 ≤ ∑ _j : Fin n, s ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
      _ = n * s ^ 2 := by simp
      _ ≤ (3 * s) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg s), sq_nonneg s]
  exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).1 h1

/-- The indices of the cubes of level `i` that can meet the ball with center `x` and radius `T`. -/
private noncomputable def vsB (i : ℕ) (x : Z 3 2) (T : ℝ) : Finset Iy :=
  Fintype.piFinset (fun j : Fin 3 =>
    Finset.Icc ⌊(2 : ℝ) ^ i * (x.1 j - T)⌋ ⌊(2 : ℝ) ^ i * (x.1 j + T)⌋) ×ˢ
  Fintype.piFinset (fun j : Fin 2 =>
    Finset.Icc ⌊(2 : ℝ) ^ i * (x.2 j - T)⌋ ⌊(2 : ℝ) ^ i * (x.2 j + T)⌋)

private lemma vs_floor_mem {i : ℕ} {a b T : ℝ} (h : |b - a| ≤ T) :
    ⌊(2 : ℝ) ^ i * b⌋ ∈ Finset.Icc ⌊(2 : ℝ) ^ i * (a - T)⌋ ⌊(2 : ℝ) ^ i * (a + T)⌋ := by
  have h1 := abs_le.1 h
  exact Finset.mem_Icc.2
    ⟨Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith [h1.1]) (by positivity)),
      Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith [h1.2]) (by positivity))⟩

private lemma vs_mem {i : ℕ} {x z : Z 3 2} {T : ℝ} (h : z ∈ Metric.closedBall x T) :
    cell i z ∈ vsB i x T := by
  have h0 : ‖z - x‖ ≤ T := by rwa [Metric.mem_closedBall, dist_eq_norm] at h
  have b1 : ‖z.1 - x.1‖ ≤ ‖z - x‖ := norm_fst_le (z - x)
  have b2 : ‖z.2 - x.2‖ ≤ ‖z - x‖ := norm_snd_le (z - x)
  have h1 : ∀ j, |z.1 j - x.1 j| ≤ T := fun j => by
    have a := vs_coord (z.1 - x.1) j
    have c : (z.1 - x.1) j = z.1 j - x.1 j := by simp
    rw [c] at a
    exact a.trans (b1.trans h0)
  have h2 : ∀ j, |z.2 j - x.2 j| ≤ T := fun j => by
    have a := vs_coord (z.2 - x.2) j
    have c : (z.2 - x.2) j = z.2 j - x.2 j := by simp
    rw [c] at a
    exact a.trans (b2.trans h0)
  exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => vs_floor_mem (h1 j),
    Fintype.mem_piFinset.2 fun j => vs_floor_mem (h2 j)⟩

private lemma vs_card {i : ℕ} {x : Z 3 2} {T : ℝ} (hT : (2 : ℝ)⁻¹ ^ i ≤ T) :
    ((vsB i x T).card : ℝ) ≤ (4 * ((2 : ℝ) ^ i * T)) ^ 5 := by
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : ∏ j : Fin 3, ((Finset.Icc ⌊(2 : ℝ) ^ i * (x.1 j - T)⌋
      ⌊(2 : ℝ) ^ i * (x.1 j + T)⌋).card : ℝ) ≤ ∏ _j : Fin 3, (4 * ((2 : ℝ) ^ i * T)) :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => vs_icc i (x.1 j) hT
  have h2 : ∏ j : Fin 2, ((Finset.Icc ⌊(2 : ℝ) ^ i * (x.2 j - T)⌋
      ⌊(2 : ℝ) ^ i * (x.2 j + T)⌋).card : ℝ) ≤ ∏ _j : Fin 2, (4 * ((2 : ℝ) ^ i * T)) :=
    Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => vs_icc i (x.2 j) hT
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1 h2
  have e : ((vsB i x T).card : ℝ) = (∏ j : Fin 3, ((Finset.Icc ⌊(2 : ℝ) ^ i * (x.1 j - T)⌋
      ⌊(2 : ℝ) ^ i * (x.1 j + T)⌋).card : ℝ)) * ∏ j : Fin 2, ((Finset.Icc
      ⌊(2 : ℝ) ^ i * (x.2 j - T)⌋ ⌊(2 : ℝ) ^ i * (x.2 j + T)⌋).card : ℝ) := by
    rw [vsB, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_mul,
      Nat.cast_prod, Nat.cast_prod]
  rw [e]
  calc _ ≤ (4 * ((2 : ℝ) ^ i * T)) ^ 3 * (4 * ((2 : ℝ) ^ i * T)) ^ 2 :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

private lemma vs_sum_le {i : ℕ} {x : Z 3 2} {T : ℝ} (hT : (2 : ℝ)⁻¹ ^ i ≤ T) (f : Iy → ℝ≥0∞)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ q, f q ≤ ENNReal.ofReal b) :
    ∑ q ∈ vsB i x T, f q ≤ ENNReal.ofReal ((4 * ((2 : ℝ) ^ i * T)) ^ 5 * b) := by
  calc ∑ q ∈ vsB i x T, f q ≤ (vsB i x T).card • ENNReal.ofReal b :=
        Finset.sum_le_card_nsmul _ _ _ fun q _ => hf q
    _ = ENNReal.ofReal ((vsB i x T).card * b) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (vs_card hT) hb)

private lemma vs_cube {i : ℕ} {q : Iy} {z w : Z 3 2} (hz : z ∈ cube i q) (hw : w ∈ cube i q) :
    w ∈ Metric.closedBall z (3 * (2 : ℝ)⁻¹ ^ i) := by
  have hz' : cell i z = q := hz
  have hw' : cell i w = q := hw
  have e : cell i w = cell i z := hw'.trans hz'.symm
  have g : ∀ a b : ℝ, ⌊(2 : ℝ) ^ i * a⌋ = ⌊(2 : ℝ) ^ i * b⌋ → |a - b| ≤ (2 : ℝ)⁻¹ ^ i := by
    intro a b hab
    have h3 : (0 : ℝ) < 2 ^ i := by positivity
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hab
    rw [← mul_sub, abs_mul, abs_of_pos h3, ← vs_two_mul i] at h1
    exact (lt_of_mul_lt_mul_left h1 h3.le).le
  have e1 : ∀ j, ⌊(2 : ℝ) ^ i * w.1 j⌋ = ⌊(2 : ℝ) ^ i * z.1 j⌋ := fun j =>
    congrFun (congrArg Prod.fst e) j
  have e2 : ∀ j, ⌊(2 : ℝ) ^ i * w.2 j⌋ = ⌊(2 : ℝ) ^ i * z.2 j⌋ := fun j =>
    congrFun (congrArg Prod.snd e) j
  have n1 : ‖w.1 - z.1‖ ≤ 3 * (2 : ℝ)⁻¹ ^ i := vs_norm (by norm_num) _ (by positivity) fun j => by
    have c : (w.1 - z.1) j = w.1 j - z.1 j := by simp
    rw [c]
    exact g _ _ (e1 j)
  have n2 : ‖w.2 - z.2‖ ≤ 3 * (2 : ℝ)⁻¹ ^ i := vs_norm (by norm_num) _ (by positivity) fun j => by
    have c : (w.2 - z.2) j = w.2 j - z.2 j := by simp
    rw [c]
    exact g _ _ (e2 j)
  rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def]
  exact max_le n1 n2

private lemma vs_meas_cube (i : ℕ) (q : Iy) : MeasurableSet (cube i q : Set (Z 3 2)) := by
  have h1 : ∀ j : Fin 3, Measurable fun z : Z 3 2 => ⌊(2 : ℝ) ^ i * z.1 j⌋ := fun j =>
    (continuous_const.mul ((vs_cc j).comp continuous_fst)).measurable.floor
  have h2 : ∀ j : Fin 2, Measurable fun z : Z 3 2 => ⌊(2 : ℝ) ^ i * z.2 j⌋ := fun j =>
    (continuous_const.mul ((vs_cc j).comp continuous_snd)).measurable.floor
  have h3 : Measurable (cell i : Z 3 2 → Iy) :=
    (measurable_pi_iff.2 h1).prodMk (measurable_pi_iff.2 h2)
  exact h3 (measurableSet_singleton q)

/-! ### The varying source -/

/-- In each cube there is a measure with at least half the largest possible mass. -/
private lemma vs_pick (K : Set (Z 3 2)) {s : ℝ} (hs5 : s < 5) (i : ℕ) (q : Iy) :
    ∃ l : Measure (Z 3 2), IsFiniteMeasure l ∧ l (K ∩ cube i q)ᶜ = 0 ∧ Frost l s 1 ∧
      l univ ≤ ENNReal.ofReal (243 * ((2 : ℝ)⁻¹ ^ i) ^ s) ∧
      ∀ σ : Measure (Z 3 2), IsFiniteMeasure σ → σ (K ∩ cube i q)ᶜ = 0 → Frost σ s 1 →
        σ.real univ ≤ 2 * l.real univ := by
  have key : ∀ σ : Measure (Z 3 2), σ (K ∩ cube i q)ᶜ = 0 → Frost σ s 1 →
      σ univ ≤ ENNReal.ofReal (243 * ((2 : ℝ)⁻¹ ^ i) ^ s) := by
    intro σ h0 hF
    have hu : σ univ ≤ σ (K ∩ cube i q) := by
      calc σ univ = σ ((K ∩ cube i q) ∪ (K ∩ cube i q)ᶜ) := by rw [union_compl_self]
        _ ≤ σ (K ∩ cube i q) + σ (K ∩ cube i q)ᶜ := measure_union_le _ _
        _ = σ (K ∩ cube i q) := by rw [h0, add_zero]
    refine hu.trans ?_
    rcases (K ∩ cube i q).eq_empty_or_nonempty with he | ⟨z, hz⟩
    · rw [he, measure_empty]
      simp
    · calc σ (K ∩ cube i q) ≤ σ (Metric.closedBall z (3 * (2 : ℝ)⁻¹ ^ i)) :=
            measure_mono fun w hw => vs_cube hz.2 hw.2
        _ ≤ ENNReal.ofReal (1 * (3 * (2 : ℝ)⁻¹ ^ i) ^ s) := hF z _ (by positivity)
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            rw [one_mul, Real.mul_rpow (by norm_num) (by positivity)]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (3 : ℝ) ^ s ≤ (3 : ℝ) ^ (5 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hs5.le
              _ = 243 := by
                  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                  norm_num)
  obtain ⟨a, ⟨l, h1, h2, h3, h5⟩, h4⟩ := vs_half
    (P := fun a => ∃ l : Measure (Z 3 2), IsFiniteMeasure l ∧ l (K ∩ cube i q)ᶜ = 0 ∧
      Frost l s 1 ∧ a = l.real univ) (B := 243 * ((2 : ℝ)⁻¹ ^ i) ^ s)
    ⟨0, 0, inferInstance, by simp, by intro x r hr; simp, by simp⟩
    (by
      rintro a ⟨l, -, -, -, rfl⟩
      exact measureReal_nonneg)
    (by
      rintro a ⟨l, -, h2, h3, rfl⟩
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (key l h2 h3))
  refine ⟨l, h1, h2, h3, key l h2 h3, fun σ a1 b1 c1 => ?_⟩
  rw [← h5]
  exact h4 _ ⟨σ, a1, b1, c1, rfl⟩

/-- At each dyadic scale one measure on `K` dominates every `s`-Frostman measure on `K` cube by
cube. -/
theorem exists_varying {K : Set (Z 3 2)} (hK : IsCompact K) {s : ℝ} (hs : 0 < s) (hs5 : s < 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ∃ ρ : Measure (Z 3 2), IsFiniteMeasure ρ ∧ ρ Kᶜ = 0 ∧
      (∀ σ : Measure (Z 3 2), IsFiniteMeasure σ → σ Kᶜ = 0 → Frost σ s 1 →
        ∀ q, σ.real (cube i q) ≤ 2 * ρ.real (cube i q)) ∧
      ρ univ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ ((i : ℝ) * (5 - s))) ∧
      (∀ x : Z 3 2, ∀ t : ℝ, 0 < t → t ≤ (2 : ℝ)⁻¹ ^ i →
        ρ (Metric.closedBall x t) ≤ ENNReal.ofReal (C * t ^ s)) ∧
      ∀ x : Z 3 2, ∀ t : ℝ, (2 : ℝ)⁻¹ ^ i ≤ t →
        ρ (Metric.closedBall x t) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ ((i : ℝ) * (5 - s)) * t ^ (5 : ℝ)) := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : Z 3 2)
  obtain ⟨R, hR1, hRR⟩ : ∃ R : ℝ, 1 ≤ R ∧ R0 ≤ R := ⟨max R0 1, le_max_right _ _, le_max_left _ _⟩
  have hKR : ∀ z ∈ K, z ∈ Metric.closedBall (0 : Z 3 2) R := fun z hz =>
    Metric.closedBall_subset_closedBall hRR (hR0 hz)
  have hRpos : 0 < R := by linarith
  have hR5 : 1 ≤ R ^ 5 := one_le_pow₀ hR1
  refine ⟨248832 * R ^ 5, by positivity, fun i => ?_⟩
  have hr0 : 0 < (2 : ℝ)⁻¹ ^ i := by positivity
  have hr1 : (2 : ℝ)⁻¹ ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  choose l hfin h0 hF hm hdom using fun q => vs_pick K hs5 i q
  have hcube0 : ∀ q, l q (cube i q)ᶜ = 0 := fun q =>
    measure_mono_null (compl_subset_compl.2 inter_subset_right) (h0 q)
  have hK0 : ∀ q, l q Kᶜ = 0 := fun q =>
    measure_mono_null (compl_subset_compl.2 inter_subset_left) (h0 q)
  obtain ⟨ρ, happ⟩ : ∃ ρ : Measure (Z 3 2), ∀ S : Set (Z 3 2),
      ρ S = ∑ q ∈ vsB i 0 R, l q S :=
    ⟨∑ q ∈ vsB i 0 R, l q, fun S => Measure.finsetSum_apply _ _ S⟩
  have hρfin : IsFiniteMeasure ρ := ⟨by
    rw [happ]
    exact ENNReal.sum_lt_top.2 fun q _ => (hfin q).measure_univ_lt_top⟩
  have hball : ∀ (x : Z 3 2) (t T b : ℝ), t ≤ T → (2 : ℝ)⁻¹ ^ i ≤ T → 0 ≤ b →
      (∀ q, l q (Metric.closedBall x t) ≤ ENNReal.ofReal b) →
      ρ (Metric.closedBall x t) ≤ ENNReal.ofReal ((4 * ((2 : ℝ) ^ i * T)) ^ 5 * b) := by
    intro x t T b htT hT hb hq
    rw [happ]
    refine le_trans (Finset.sum_le_sum_of_ne_zero fun q _ hne => ?_) (vs_sum_le (x := x) hT _ hb hq)
    by_contra hnot
    refine hne (measure_mono_null (fun z hz => Set.mem_compl fun hzq => ?_) (hcube0 q))
    have e : cell i z = q := hzq
    refine hnot ?_
    rw [← e]
    exact vs_mem (Metric.closedBall_subset_closedBall htT hz)
  have hpw := vs_pw i s
  refine ⟨ρ, hρfin, ?_, ?_, ?_, ?_, ?_⟩
  · rw [happ]
    exact Finset.sum_eq_zero fun q _ => hK0 q
  · intro σ hσf hσK hσF q
    by_cases hq : q ∈ vsB i 0 R
    · have c1 : (σ.restrict (cube i q)) (K ∩ cube i q)ᶜ = 0 := by
        rw [compl_inter]
        refine measure_union_null ?_ ?_
        · exact nonpos_iff_eq_zero.1 ((Measure.restrict_le_self _).trans hσK.le)
        · rw [Measure.restrict_apply (vs_meas_cube i q).compl, compl_inter_self, measure_empty]
      have c2 : Frost (σ.restrict (cube i q)) s 1 := fun x r hr =>
        (Measure.restrict_le_self _).trans (hσF x r hr)
      have hd := hdom q (σ.restrict (cube i q)) inferInstance c1 c2
      have e1 : (σ.restrict (cube i q)).real univ = σ.real (cube i q) := by
        rw [measureReal_def, measureReal_def, Measure.restrict_apply_univ]
      have e3 : l q univ ≤ ρ (cube i q) := by
        calc l q univ = l q (cube i q ∪ (cube i q)ᶜ) := by rw [union_compl_self]
          _ ≤ l q (cube i q) + l q (cube i q)ᶜ := measure_union_le _ _
          _ = l q (cube i q) := by rw [hcube0, add_zero]
          _ ≤ ∑ p ∈ vsB i 0 R, l p (cube i q) :=
              Finset.single_le_sum (f := fun p => l p (cube i q)) (fun _ _ => by simp) hq
          _ = ρ (cube i q) := (happ _).symm
      have e2 : (l q).real univ ≤ ρ.real (cube i q) :=
        ENNReal.toReal_mono (measure_ne_top ρ _) e3
      rw [e1] at hd
      linarith
    · have e0 : σ (cube i q) = 0 := by
        refine measure_mono_null (fun z hz => Set.mem_compl fun hzK => hq ?_) hσK
        have e : cell i z = q := hz
        rw [← e]
        exact vs_mem (hKR z hzK)
      have e1 : σ.real (cube i q) = 0 := by rw [measureReal_def, e0, ENNReal.toReal_zero]
      rw [e1]
      have := measureReal_nonneg (μ := ρ) (s := cube i q)
      linarith
  · rw [happ]
    refine (vs_sum_le (hr1.trans hR1) _ (by positivity) hm).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [← hpw]
    ring
  · intro x t ht htr
    refine (hball x t _ (t ^ s) htr le_rfl (by positivity) fun q => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have := hF q x t ht
      rwa [one_mul] at this
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [vs_two_mul]
      linarith
  · intro x t htr
    have ht : 0 < t := hr0.trans_le htr
    refine (hball x t t (243 * ((2 : ℝ)⁻¹ ^ i) ^ s) le_rfl htr (by positivity) fun q =>
      (measure_mono (subset_univ _)).trans (hm q)).trans (ENNReal.ofReal_le_ofReal ?_)
    have e5 : t ^ (5 : ℝ) = t ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← hpw, e5]
    have h9 : 0 ≤ 248832 * (((2 : ℝ) ^ i) ^ 5 * ((2 : ℝ)⁻¹ ^ i) ^ s * t ^ 5) := by positivity
    calc (4 * ((2 : ℝ) ^ i * t)) ^ 5 * (243 * ((2 : ℝ)⁻¹ ^ i) ^ s) =
          1 * (248832 * (((2 : ℝ) ^ i) ^ 5 * ((2 : ℝ)⁻¹ ^ i) ^ s * t ^ 5)) := by ring
      _ ≤ R ^ 5 * (248832 * (((2 : ℝ) ^ i) ^ 5 * ((2 : ℝ)⁻¹ ^ i) ^ s * t ^ 5)) :=
          mul_le_mul_of_nonneg_right hR5 h9
      _ = _ := by ring
/-! ### Gaussian energies of a source -/

private lemma vs_pt {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (z w : Z 3 2) :
    ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ≤
      ∑' L : ℕ, (Metric.closedBall z (((L : ℝ) + 1) * t)).indicator
        (fun _ => ENNReal.ofReal (Real.exp (-c * L))) w := by
  have h0 : 0 ≤ ‖z - w‖ / t := by positivity
  have h1 : ((⌊‖z - w‖ / t⌋₊ : ℕ) : ℝ) ≤ ‖z - w‖ / t := Nat.floor_le h0
  have h2 : ‖z - w‖ / t < ((⌊‖z - w‖ / t⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  refine le_trans ?_ (ENNReal.le_tsum ⌊‖z - w‖ / t⌋₊)
  have hw : w ∈ Metric.closedBall z ((((⌊‖z - w‖ / t⌋₊ : ℕ) : ℝ) + 1) * t) := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact ((div_lt_iff₀ ht).1 h2).le
  rw [Set.indicator_of_mem hw]
  exact ENNReal.ofReal_le_ofReal (vs_exp_le hc _ h1)

private lemma vs_cont_exp (c t : ℝ) (z : Z 3 2) :
    Continuous fun w : Z 3 2 => Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2) := by
  have h : Continuous fun w : Z 3 2 => ‖z - w‖ := (continuous_const.sub continuous_id).norm
  exact Real.continuous_exp.comp ((continuous_const.mul (h.pow 2)).div_const _)

private lemma vs_inner {c t D : ℝ} (hc : 0 < c) (ht : 0 < t) (hD : 0 ≤ D) {ρ : Measure (Z 3 2)}
    (z : Z 3 2)
    (h : ∀ L : ℕ, ρ (Metric.closedBall z (((L : ℝ) + 1) * t)) ≤
      ENNReal.ofReal (D * ((L : ℝ) + 1) ^ 5)) :
    ∫ w, Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2) ∂ρ ≤
      D * ∑' L : ℕ, Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5 := by
  have hsum := vs_summable hc
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => (Real.exp_pos _).le)
    (vs_cont_exp c t z).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hD (tsum_nonneg fun L => by positivity)) ?_
  calc ∫⁻ w, ENNReal.ofReal (Real.exp (-c * ‖z - w‖ ^ 2 / t ^ 2)) ∂ρ
      ≤ ∫⁻ w, ∑' L : ℕ, (Metric.closedBall z (((L : ℝ) + 1) * t)).indicator
          (fun _ => ENNReal.ofReal (Real.exp (-c * L))) w ∂ρ :=
        lintegral_mono fun w => vs_pt hc ht z w
    _ = ∑' L : ℕ, ∫⁻ w, (Metric.closedBall z (((L : ℝ) + 1) * t)).indicator
          (fun _ => ENNReal.ofReal (Real.exp (-c * L))) w ∂ρ :=
        lintegral_tsum fun L =>
          (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable
    _ = ∑' L : ℕ, ENNReal.ofReal (Real.exp (-c * L)) *
          ρ (Metric.closedBall z (((L : ℝ) + 1) * t)) :=
        tsum_congr fun L => lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
    _ ≤ ∑' L : ℕ, ENNReal.ofReal (D * (Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5)) :=
        ENNReal.tsum_le_tsum fun L => by
          calc ENNReal.ofReal (Real.exp (-c * L)) * ρ (Metric.closedBall z (((L : ℝ) + 1) * t))
              ≤ ENNReal.ofReal (Real.exp (-c * L)) * ENNReal.ofReal (D * ((L : ℝ) + 1) ^ 5) :=
                mul_le_mul_of_nonneg_left (h L) (by simp)
            _ = ENNReal.ofReal (D * (Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5)) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
                congr 1
                ring
    _ = ENNReal.ofReal (D * ∑' L : ℕ, Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun L => by positivity) (hsum.mul_left D),
          tsum_mul_left]

private lemma vs_gZ {c t D : ℝ} (hc : 0 < c) (ht : 0 < t) (hD : 0 ≤ D) {ρ : Measure (Z 3 2)}
    [IsFiniteMeasure ρ]
    (h : ∀ (z : Z 3 2) (L : ℕ), ρ (Metric.closedBall z (((L : ℝ) + 1) * t)) ≤
      ENNReal.ofReal (D * ((L : ℝ) + 1) ^ 5)) :
    gZ c t ρ ≤ ρ.real univ * (D * ∑' L : ℕ, Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5) := by
  unfold gZ
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun z => integral_nonneg fun w => (Real.exp_pos _).le)
    (integrable_const (D * ∑' L : ℕ, Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5))
    (Eventually.of_forall fun z => vs_inner hc ht hD z (h z))).trans ?_
  rw [integral_const, smul_eq_mul]

/-- The bounds of `exists_varying` for one measure, with `r = 2^{-i}`. -/
private def Src (s C : ℝ) (i : ℕ) (ρ : Measure (Z 3 2)) : Prop :=
  ρ univ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ ((i : ℝ) * (5 - s))) ∧
  (∀ x : Z 3 2, ∀ t : ℝ, 0 < t → t ≤ (2 : ℝ)⁻¹ ^ i →
    ρ (Metric.closedBall x t) ≤ ENNReal.ofReal (C * t ^ s)) ∧
  ∀ x : Z 3 2, ∀ t : ℝ, (2 : ℝ)⁻¹ ^ i ≤ t →
    ρ (Metric.closedBall x t) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ ((i : ℝ) * (5 - s)) * t ^ (5 : ℝ))

private lemma vs_ball {s C : ℝ} (hs : 0 < s) (hs5 : s < 5) (hC : 0 < C) {i : ℕ}
    {ρ : Measure (Z 3 2)} (hρ : Src s C i ρ) {t : ℝ} (ht : 0 < t) (htr : t ≤ (2 : ℝ)⁻¹ ^ i)
    (z : Z 3 2) (L : ℕ) :
    ρ (Metric.closedBall z (((L : ℝ) + 1) * t)) ≤
      ENNReal.ofReal (C * t ^ s * ((L : ℝ) + 1) ^ 5) := by
  have hW : (2 : ℝ) ^ ((i : ℝ) * (5 - s)) * ((2 : ℝ)⁻¹ ^ i) ^ (5 - s) ≤ 1 := by
    rw [vs_rpow, ← Real.rpow_add (by norm_num)]
    refine le_of_eq ?_
    rw [show (i : ℝ) * (5 - s) + -(i : ℝ) * (5 - s) = 0 by ring, Real.rpow_zero]
  have hX : 1 ≤ (L : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) L
    linarith
  obtain ⟨a1, a2⟩ := vs_scale hs hs5 ht htr hX (by positivity) hW
  rcases le_total (((L : ℝ) + 1) * t) ((2 : ℝ)⁻¹ ^ i) with h | h
  · refine (hρ.2.1 z _ (by positivity) h).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * (((L : ℝ) + 1) * t) ^ s ≤ C * (((L : ℝ) + 1) ^ 5 * t ^ s) :=
          mul_le_mul_of_nonneg_left a1 hC.le
      _ = _ := by ring
  · refine (hρ.2.2 z _ h).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * (2 : ℝ) ^ ((i : ℝ) * (5 - s)) * (((L : ℝ) + 1) * t) ^ (5 : ℝ) =
          C * ((2 : ℝ) ^ ((i : ℝ) * (5 - s)) * (((L : ℝ) + 1) * t) ^ (5 : ℝ)) := by ring
      _ ≤ C * (((L : ℝ) + 1) ^ 5 * t ^ s) := mul_le_mul_of_nonneg_left a2 hC.le
      _ = _ := by ring

private lemma vs_gZ_le {s C c : ℝ} (hs : 0 < s) (hs5 : s < 5) (hC : 0 < C) (hc : 0 < c) {i : ℕ}
    {ρ : Measure (Z 3 2)} [IsFiniteMeasure ρ] (hρ : Src s C i ρ) {t : ℝ} (ht : 0 < t)
    (htr : t ≤ (2 : ℝ)⁻¹ ^ i) :
    gZ c t ρ ≤ (C * C * ∑' L : ℕ, Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5) *
      ((2 : ℝ) ^ ((i : ℝ) * (5 - s)) * t ^ s) := by
  have hS : 0 ≤ ∑' L : ℕ, Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5 :=
    tsum_nonneg fun L => by positivity
  have h1 : ρ.real univ ≤ C * (2 : ℝ) ^ ((i : ℝ) * (5 - s)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hρ.1
  refine (vs_gZ hc ht (D := C * t ^ s) (by positivity)
    fun z L => vs_ball hs hs5 hC hρ ht htr z L).trans ?_
  refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity) hS)).trans (le_of_eq ?_)
  ring

/-! ### Measurability in the matrix -/

private lemma vs_PA_apply (A : Mat 3 2) (z : Z 3 2) (i : Fin 2) :
    PA A z i = z.2 i - ∑ j, A i j * z.1 j := by
  first
    | rfl
    | simp [PA, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma vs_inner_PA (A : Mat 3 2) (z : Z 3 2) (ξ : E 2) :
    (inner ℝ (PA A z) ξ : ℝ) = ∑ i, ξ i * (z.2 i - ∑ j, A i j * z.1 j) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← vs_PA_apply]
  first
    | rfl
    | simp
    | (simp; ring)

private lemma vs_cont_PA (A : Mat 3 2) : Continuous (PA A : Z 3 2 → E 2) := by
  have h : Continuous (Matrix.toEuclideanLin A) := LinearMap.continuous_of_finiteDimensional _
  exact continuous_snd.sub (h.comp continuous_fst)

private lemma vs_cont_inner : Continuous fun p : (Mat 3 2 × E 2) × Z 3 2 =>
    (inner ℝ (PA p.1.1 p.2) p.1.2 : ℝ) := by
  have hA : ∀ i j, Continuous fun p : (Mat 3 2 × E 2) × Z 3 2 => p.1.1 i j := fun i j =>
    (continuous_fst.comp continuous_fst).matrix_elem i j
  have hx : ∀ i, Continuous fun p : (Mat 3 2 × E 2) × Z 3 2 => p.1.2 i := fun i =>
    (vs_cc i).comp (continuous_snd.comp continuous_fst)
  have h1 : ∀ i, Continuous fun p : (Mat 3 2 × E 2) × Z 3 2 => p.2.1 i := fun i =>
    (vs_cc i).comp (continuous_fst.comp continuous_snd)
  have h2 : ∀ i, Continuous fun p : (Mat 3 2 × E 2) × Z 3 2 => p.2.2 i := fun i =>
    (vs_cc i).comp (continuous_snd.comp continuous_snd)
  simp only [vs_inner_PA]
  exact continuous_finsetSum _ fun i _ => (hx i).mul
    ((h2 i).sub (continuous_finsetSum _ fun j _ => (hA i j).mul (h1 j)))

private lemma vs_charFun (ρ : Measure (Z 3 2)) (A : Mat 3 2) (ξ : E 2) :
    charFun (ρ.map (PA A)) ξ = ∫ z, Complex.exp ((inner ℝ (PA A z) ξ : ℝ) * Complex.I) ∂ρ := by
  have h' : Continuous fun x : E 2 => (inner ℝ x ξ : ℝ) := by fun_prop
  have h : Continuous fun x : E 2 => Complex.exp ((inner ℝ x ξ : ℝ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h').mul continuous_const)
  rw [charFun_apply]
  exact integral_map (vs_cont_PA A).measurable.aemeasurable h.aestronglyMeasurable

private lemma vs_meas_SE (ρ : Measure (Z 3 2)) [IsFiniteMeasure ρ] (t : ℝ) :
    Measurable fun A : Mat 3 2 => SE 1 t (ρ.map (PA A)) := by
  haveI : SecondCountableTopology (Mat 3 2) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 3 → ℝ))
  have h0 : Continuous fun p : (Mat 3 2 × E 2) × Z 3 2 =>
      Complex.exp ((inner ℝ (PA p.1.1 p.2) p.1.2 : ℝ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp vs_cont_inner).mul
      continuous_const)
  have h1 : StronglyMeasurable fun p : Mat 3 2 × E 2 =>
      ∫ z, Complex.exp ((inner ℝ (PA p.1 z) p.2 : ℝ) * Complex.I) ∂ρ := by
    have h1' := MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := ρ)
      h0.stronglyMeasurable
    exact h1'
  have hn : Continuous fun p : Mat 3 2 × E 2 => t ^ 2 * ‖p.2‖ ^ 2 :=
    continuous_const.mul (continuous_snd.norm.pow 2)
  have h2 : StronglyMeasurable fun p : Mat 3 2 × E 2 =>
      ‖∫ z, Complex.exp ((inner ℝ (PA p.1 z) p.2 : ℝ) * Complex.I) ∂ρ‖ ^ 2 *
        (t ^ 2 * ‖p.2‖ ^ 2) ^ (2 * 1) *
        Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (t ^ 2 * ‖p.2‖ ^ 2) / 2) :=
    ((h1.norm.pow 2).mul (hn.pow (2 * 1)).stronglyMeasurable).mul
      (Real.continuous_exp.comp ((continuous_const.mul hn).div_const 2)).stronglyMeasurable
  have h3 : StronglyMeasurable fun A : Mat 3 2 => ∫ ξ : E 2,
      ‖∫ z, Complex.exp ((inner ℝ (PA A z) ξ : ℝ) * Complex.I) ∂ρ‖ ^ 2 *
        (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * 1) * Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
    have h3' := MeasureTheory.StronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (E 2))) h2
    exact h3'
  have e : (fun A : Mat 3 2 => SE 1 t (ρ.map (PA A))) = fun A : Mat 3 2 => ∫ ξ : E 2,
      ‖∫ z, Complex.exp ((inner ℝ (PA A z) ξ : ℝ) * Complex.I) ∂ρ‖ ^ 2 *
        (t ^ 2 * ‖ξ‖ ^ 2) ^ (2 * 1) * Real.exp (-(4 : ℝ)⁻¹ ^ 1 * (t ^ 2 * ‖ξ‖ ^ 2) / 2) := by
    funext A
    unfold SE
    simp only [vs_charFun]
  rw [e]
  exact h3.measurable

/-! ### The source bound for almost every matrix -/

private lemma vs_iUnion_box : (⋃ n : ℕ, box 3 2 ((n : ℝ) + 1)) = (univ : Set (Mat 3 2)) := by
  refine eq_univ_of_forall fun A => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ i : Fin 2, ∑ j : Fin 3, |A i j|)
  refine mem_iUnion.2 ⟨n, ?_⟩
  change ∀ i j, |A i j| ≤ (n : ℝ) + 1
  intro i j
  have h1 : |A i j| ≤ ∑ j : Fin 3, |A i j| :=
    Finset.single_le_sum (f := fun j : Fin 3 => |A i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j : Fin 3, |A i j| ≤ ∑ i : Fin 2, ∑ j : Fin 3, |A i j| :=
    Finset.single_le_sum (f := fun i : Fin 2 => ∑ j : Fin 3, |A i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

private lemma vs_ae_SE {s C ε : ℝ} (hs : 0 < s) (hs5 : s < 5) (hC : 0 < C) (hε : 0 < ε)
    (ρ : ℕ → Measure (Z 3 2)) (hfin : ∀ i, IsFiniteMeasure (ρ i)) (hρ : ∀ i, Src s C i (ρ i)) :
    ∀ᵐ A : Mat 3 2, ∃ CA : ℝ, 0 ≤ CA ∧ ∀ i l : ℕ, i ≤ l →
      SE 1 ((2 : ℝ)⁻¹ ^ l) ((ρ i).map (PA A)) ≤
        CA * (2 : ℝ) ^ ((i : ℝ) * (5 - s + ε) - (l : ℝ) * (s - 2 - ε)) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure (Mat 3 2))), ← vs_iUnion_box,
    ae_restrict_iUnion_iff]
  intro N
  obtain ⟨C1, c, hC1, hc, H⟩ := lintegral_SE_le (k := 3) (m := 2) (by norm_num) (by norm_num) 1
    (by norm_num) ((N : ℝ) + 1) (by positivity)
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = ∑' L : ℕ, Real.exp (-c * L) * ((L : ℝ) + 1) ^ 5 := ⟨_, rfl⟩
  have hS : 0 ≤ S := by
    rw [hSd]
    exact tsum_nonneg fun L => by positivity
  have hq0 : 0 ≤ (2 : ℝ) ^ (-ε) := by positivity
  have hq1 : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeo : Summable fun n : ℕ => ((2 : ℝ) ^ (-ε)) ^ n := summable_geometric_of_lt_one hq0 hq1
  have hb : Summable fun p : ℕ × ℕ =>
      (C1 * (C * C * S)) *
        (((2 : ℝ) ^ (-ε)) ^ p.1 * ((2 : ℝ) ^ (-ε)) ^ p.2) :=
    (Summable.mul_of_nonneg hgeo hgeo (fun n => pow_nonneg hq0 n)
      (fun n => pow_nonneg hq0 n)).mul_left _
  have hbc := vs_bc (μ := (volume : Measure (Mat 3 2)).restrict (box 3 2 ((N : ℝ) + 1)))
    (fun (p : ℕ × ℕ) (A : Mat 3 2) =>
      ENNReal.ofReal ((2 : ℝ) ^ (-((p.1 : ℝ) * (5 - s + ε) -
        ((p.1 + p.2 : ℕ) : ℝ) * (s - 2 - ε)))) *
      ENNReal.ofReal (SE 1 ((2 : ℝ)⁻¹ ^ (p.1 + p.2)) ((ρ p.1).map (PA A))))
    (fun p => by
      haveI := hfin p.1
      exact (vs_meas_SE (ρ p.1) _).ennreal_ofReal.const_mul _)
    hb (fun p => by positivity) (fun p => by
      haveI := hfin p.1
      refine (le_of_eq (lintegral_const_mul _ (vs_meas_SE (ρ p.1) _).ennreal_ofReal)).trans ?_
      have ht : 0 < (2 : ℝ)⁻¹ ^ (p.1 + p.2) := by positivity
      have htr : (2 : ℝ)⁻¹ ^ (p.1 + p.2) ≤ (2 : ℝ)⁻¹ ^ p.1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
      have h1 := H (ρ p.1) _ ht
      have h2 := vs_gZ_le hs hs5 hC hc (hρ p.1) ht htr
      rw [← hSd] at h2
      have h3 := vs_weight (s := s) hε p.1 p.2
      refine (mul_le_mul_of_nonneg_left h1 (by simp)).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : 0 ≤ C1 * ((2 : ℝ)⁻¹ ^ (p.1 + p.2)) ^ (-((2 : ℕ) : ℝ)) := by positivity
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h4)
        (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3
        (show 0 ≤ C1 * (C * C * S) by positivity))
      ring)
  filter_upwards [hbc] with A hA
  obtain ⟨CA, hCA, h⟩ := hA
  refine ⟨CA, hCA, fun i l hil => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hil
  have h1 : ENNReal.ofReal ((2 : ℝ) ^ (-((i : ℝ) * (5 - s + ε) -
      ((i + n : ℕ) : ℝ) * (s - 2 - ε)))) *
      ENNReal.ofReal (SE 1 ((2 : ℝ)⁻¹ ^ (i + n)) ((ρ i).map (PA A))) ≤ ENNReal.ofReal CA :=
    h (i, n)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hCA] at h1
  have h2 : (2 : ℝ) ^ (-((i : ℝ) * (5 - s + ε) - ((i + n : ℕ) : ℝ) * (s - 2 - ε))) *
      (2 : ℝ) ^ ((i : ℝ) * (5 - s + ε) - ((i + n : ℕ) : ℝ) * (s - 2 - ε)) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have h3 : 0 ≤ (2 : ℝ) ^ ((i : ℝ) * (5 - s + ε) - ((i + n : ℕ) : ℝ) * (s - 2 - ε)) := by
    positivity
  have h4 := mul_le_mul_of_nonneg_right h1 h3
  refine le_trans (le_of_eq ?_) h4
  rw [mul_right_comm, h2, one_mul]
/-! ### One step of the iteration -/

private lemma vs_gE_nonneg (t : ℝ) (α β : Measure (E 2)) : 0 ≤ gE t α β :=
  integral_nonneg fun _ => integral_nonneg fun _ => (Real.exp_pos _).le

private lemma vs_J_nonneg {t : ℝ} (ht : 0 < t) (α β : Measure (E 2)) : 0 ≤ J t α β :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (vs_gE_nonneg t α β)

private lemma vs_dyadic {ν : Measure (E 2)} [IsFiniteMeasure ν] {γ C : ℝ} (hγ : 0 ≤ γ)
    (hC : 0 ≤ C) (h : ∀ i : ℕ, gE ((2 : ℝ)⁻¹ ^ i) ν ν ≤ C * ((2 : ℝ)⁻¹ ^ i) ^ γ) :
    ∀ t : ℝ, 0 < t → t ≤ 1 → gE t ν ν ≤ 4 * C * t ^ γ := by
  intro t ht ht1
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one ht ht1
    (show (0 : ℝ) < 2⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hr0 : 0 < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
  have h1 := gE_doubling ν hr0 hn1.le
  have h2 : t / (2 : ℝ)⁻¹ ^ (n + 1) ≤ 2 := by
    rw [div_le_iff₀ hr0, pow_succ]
    linarith
  have h3 : (t / (2 : ℝ)⁻¹ ^ (n + 1)) ^ ((2 : ℕ) : ℝ) ≤ 4 := by
    rw [Real.rpow_natCast]
    calc (t / (2 : ℝ)⁻¹ ^ (n + 1)) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = 4 := by norm_num
  have h4 : ((2 : ℝ)⁻¹ ^ (n + 1)) ^ γ ≤ t ^ γ := Real.rpow_le_rpow hr0.le hn1.le hγ
  calc gE t ν ν ≤ (t / (2 : ℝ)⁻¹ ^ (n + 1)) ^ ((2 : ℕ) : ℝ) * gE ((2 : ℝ)⁻¹ ^ (n + 1)) ν ν := h1
    _ ≤ 4 * gE ((2 : ℝ)⁻¹ ^ (n + 1)) ν ν := mul_le_mul_of_nonneg_right h3 (vs_gE_nonneg _ _ _)
    _ ≤ 4 * (C * ((2 : ℝ)⁻¹ ^ (n + 1)) ^ γ) := mul_le_mul_of_nonneg_left (h _) (by norm_num)
    _ ≤ 4 * (C * t ^ γ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hC) (by norm_num)
    _ = 4 * C * t ^ γ := by ring

/-- The differences of the pairing over the scales below `2^{-i}`. -/
private lemma vs_diff {CD CA Cb s ε β : ℝ} (hCD0 : 0 ≤ CD) (hCA : 0 ≤ CA)
    {α ν : Measure (E 2)} {i l : ℕ}
    (hD : |dop 1 (fun l ↦ J ((2 : ℝ)⁻¹ ^ l) α ν) l| ≤ CD * √(SE 1 ((2 : ℝ)⁻¹ ^ l) α) *
      √(((2 : ℝ)⁻¹ ^ l) ^ (-((2 : ℕ) : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) ν ν))
    (hS : SE 1 ((2 : ℝ)⁻¹ ^ l) α ≤
      CA * (2 : ℝ) ^ ((i : ℝ) * (5 - s + ε) - (l : ℝ) * (s - 2 - ε)))
    (hE : gE ((2 : ℝ)⁻¹ ^ l) ν ν ≤ Cb * ((2 : ℝ)⁻¹ ^ l) ^ β) :
    |J ((2 : ℝ)⁻¹ ^ (l + 1)) α ν - J ((2 : ℝ)⁻¹ ^ l) α ν| ≤
      (CD * √(CA * Cb) * (2 : ℝ) ^ ((i : ℝ) * (5 - s + ε) / 2)) *
        ((2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) ^ l := by
  have e1 : dop 1 (fun l ↦ J ((2 : ℝ)⁻¹ ^ l) α ν) l =
      J ((2 : ℝ)⁻¹ ^ (l + 1)) α ν - J ((2 : ℝ)⁻¹ ^ l) α ν := by
    change J ((2 : ℝ)⁻¹ ^ (l + 1)) α ν - (4 : ℝ)⁻¹ ^ 0 * J ((2 : ℝ)⁻¹ ^ l) α ν = _
    rw [pow_zero, one_mul]
  rw [e1] at hD
  have h1 : ((2 : ℝ)⁻¹ ^ l) ^ (-((2 : ℕ) : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) ν ν ≤
      Cb * (2 : ℝ) ^ (-(l : ℝ) * (β - 2)) := by
    refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans (le_of_eq ?_)
    have h2 : (2 : ℝ) ^ (-(l : ℝ) * (β - 2)) =
        (2 : ℝ) ^ (-(l : ℝ) * -((2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(l : ℝ) * β) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [vs_rpow, vs_rpow, h2]
    ring
  have h3 : √(SE 1 ((2 : ℝ)⁻¹ ^ l) α) *
      √(((2 : ℝ)⁻¹ ^ l) ^ (-((2 : ℕ) : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) ν ν) ≤
      √(CA * Cb) * (2 : ℝ) ^ ((((i : ℝ) * (5 - s + ε) - (l : ℝ) * (s - 2 - ε)) +
        -(l : ℝ) * (β - 2)) / 2) := by
    rw [← vs_sqrt hCA]
    exact mul_le_mul (Real.sqrt_le_sqrt hS) (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have h4 : (2 : ℝ) ^ ((((i : ℝ) * (5 - s + ε) - (l : ℝ) * (s - 2 - ε)) +
        -(l : ℝ) * (β - 2)) / 2) =
      (2 : ℝ) ^ ((i : ℝ) * (5 - s + ε) / 2) * ((2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) ^ l := by
    rw [← vs_geom, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [h4] at h3
  calc _ ≤ CD * √(SE 1 ((2 : ℝ)⁻¹ ^ l) α) *
        √(((2 : ℝ)⁻¹ ^ l) ^ (-((2 : ℕ) : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) ν ν) := hD
    _ = CD * (√(SE 1 ((2 : ℝ)⁻¹ ^ l) α) *
        √(((2 : ℝ)⁻¹ ^ l) ^ (-((2 : ℕ) : ℝ)) * gE ((2 : ℝ)⁻¹ ^ l) ν ν)) := by ring
    _ ≤ CD * (√(CA * Cb) * ((2 : ℝ) ^ ((i : ℝ) * (5 - s + ε) / 2) *
        ((2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) ^ l)) := mul_le_mul_of_nonneg_left h3 hCD0
    _ = _ := by ring

/-- The exponents of one step. -/
private lemma vs_exps (i : ℕ) (s ε β : ℝ) :
    (2 : ℝ) ^ ((i : ℝ) * (5 - s + ε) / 2) * ((2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) ^ i =
      (2 : ℝ) ^ (i * 2) * ((2 : ℝ)⁻¹ ^ i) ^ ((β + (2 * s - 5 - 2 * ε)) / 2) := by
  rw [← vs_geom, vs_rpow, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

private lemma vs_step {s ε CA β : ℝ} (hε : 0 < ε) (hε3 : ε < s - 3) (hCA : 0 ≤ CA) {A : Mat 3 2}
    {ρ : ℕ → Measure (Z 3 2)} (hfin : ∀ i, IsFiniteMeasure (ρ i)) {σ : Measure (Z 3 2)}
    [IsFiniteMeasure σ] (hdom : ∀ i q, σ.real (cube i q) ≤ 2 * (ρ i).real (cube i q))
    (hSE : ∀ i l : ℕ, i ≤ l → SE 1 ((2 : ℝ)⁻¹ ^ l) ((ρ i).map (PA A)) ≤
      CA * (2 : ℝ) ^ ((i : ℝ) * (5 - s + ε) - (l : ℝ) * (s - 2 - ε)))
    (hβ : 4 - s + ε < β)
    (hlim : ∀ i, Tendsto (fun l : ℕ => J ((2 : ℝ)⁻¹ ^ l) ((ρ i).map (PA A)) (σ.map (PA A)))
      atTop (𝓝 0))
    (hP : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → gE t (σ.map (PA A)) (σ.map (PA A)) ≤ C * t ^ β) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → gE t (σ.map (PA A)) (σ.map (PA A)) ≤
      C * t ^ ((β + (2 * s - 5 - 2 * ε)) / 2) := by
  obtain ⟨Cb, hCb⟩ := hP
  obtain ⟨CD, hCD0, hCD⟩ := dop_J_le 2 1
  obtain ⟨c, hc, hcomp⟩ := comparison A
  have hq0 : 0 < (2 : ℝ) ^ (-((s + β - 4 - ε) / 2)) := by positivity
  have hq1 : (2 : ℝ) ^ (-((s + β - 4 - ε) / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q : 0 < 1 - (2 : ℝ) ^ (-((s + β - 4 - ε) / 2)) := by linarith
  have hC3 : 0 ≤ CD * √(CA * Cb) / (1 - (2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) * (2 / c) :=
    mul_nonneg (div_nonneg (mul_nonneg hCD0 (Real.sqrt_nonneg _)) h1q.le)
      (div_nonneg (by norm_num) hc.le)
  refine ⟨_, vs_dyadic (by linarith) hC3 fun i => ?_⟩
  haveI := hfin i
  have hJ : J ((2 : ℝ)⁻¹ ^ i) ((ρ i).map (PA A)) (σ.map (PA A)) ≤
      CD * √(CA * Cb) * (2 : ℝ) ^ ((i : ℝ) * (5 - s + ε) / 2) /
        (1 - (2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) * ((2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) ^ i :=
    vs_tel (a := fun l : ℕ => J ((2 : ℝ)⁻¹ ^ l) ((ρ i).map (PA A)) (σ.map (PA A))) hq0 hq1 i
      (fun l hl => vs_diff hCD0 hCA (hCD _ _ l) (hSE i l hl)
        (hCb _ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))) (hlim i)
  have hc1 := hcomp (ρ i) σ i (1 / 2) (by norm_num) fun q => by linarith [hdom i q]
  have h5 := hc1.trans hJ
  have h6 := vs_exps i s ε β
  have h2i : (0 : ℝ) < 2 ^ (i * 2) := by positivity
  have h7 : CD * √(CA * Cb) * (2 : ℝ) ^ ((i : ℝ) * (5 - s + ε) / 2) /
        (1 - (2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) * ((2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) ^ i =
      CD * √(CA * Cb) / (1 - (2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) *
        ((2 : ℝ) ^ (i * 2) * ((2 : ℝ)⁻¹ ^ i) ^ ((β + (2 * s - 5 - 2 * ε)) / 2)) := by
    rw [← h6]
    ring
  rw [h7] at h5
  have hpos : 0 < c * (1 / 2) * (2 : ℝ) ^ (i * 2) := by positivity
  refine le_of_mul_le_mul_left (h5.trans (le_of_eq ?_)) hpos
  have hc0 : c * (2 / c) = 2 := by field_simp
  calc _ = CD * √(CA * Cb) / (1 - (2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) * (2 / 2) *
        ((2 : ℝ) ^ (i * 2) * ((2 : ℝ)⁻¹ ^ i) ^ ((β + (2 * s - 5 - 2 * ε)) / 2)) := by ring
    _ = CD * √(CA * Cb) / (1 - (2 : ℝ) ^ (-((s + β - 4 - ε) / 2))) * ((c * (2 / c)) / 2) *
        ((2 : ℝ) ^ (i * 2) * ((2 : ℝ)⁻¹ ^ i) ^ ((β + (2 * s - 5 - 2 * ε)) / 2)) := by rw [hc0]
    _ = _ := by ring

/-- Each measure of the family is a Frostman measure, with a constant that depends on the scale. -/
private lemma vs_frost {s C : ℝ} (hs : 0 < s) (hC : 0 < C) {i : ℕ} {ρ : Measure (Z 3 2)}
    (hρ : Src s C i ρ) : Frost ρ s (C * ((2 : ℝ) ^ i) ^ 5) := by
  intro x t ht
  have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ i) ^ 5 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  rcases le_total t ((2 : ℝ)⁻¹ ^ i) with h | h
  · refine (hρ.2.1 x t ht h).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc C = C * 1 := (mul_one C).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hC.le
  · refine ((measure_mono (subset_univ _)).trans hρ.1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← vs_pw]
    have h2 : ((2 : ℝ)⁻¹ ^ i) ^ s ≤ t ^ s := Real.rpow_le_rpow (by positivity) h hs.le
    calc C * (((2 : ℝ) ^ i) ^ 5 * ((2 : ℝ)⁻¹ ^ i) ^ s) =
          C * ((2 : ℝ) ^ i) ^ 5 * ((2 : ℝ)⁻¹ ^ i) ^ s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The pairing with a fixed source tends to zero. -/
private lemma vs_lim {K : Set (Z 3 2)} (hK : IsCompact K) {s Cμ : ℝ} (h3 : 3 < s) (h4 : s < 7 / 2)
    {μ : Measure (Z 3 2)} [IsFiniteMeasure μ] (hμK : μ Kᶜ = 0) (hμ : Frost μ s Cμ) {A : Mat 3 2}
    (hA : GoodSource 5 μ s A) {σ : Measure (Z 3 2)} [IsFiniteMeasure σ] {F : Set (Z 3 2)}
    (hF : IsCompact F) (hFs : F ⊆ sing A K) (hσ : σ Fᶜ = 0) {β : ℝ} (hβ : 4 - s < β) (hβ2 : β ≤ 2)
    (hP : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → gE t (σ.map (PA A)) (σ.map (PA A)) ≤ C * t ^ β) :
    Tendsto (fun l : ℕ => J ((2 : ℝ)⁻¹ ^ l) (μ.map (PA A)) (σ.map (PA A))) atTop (𝓝 0) := by
  obtain ⟨Cb, hCb⟩ := hP
  obtain ⟨C, hC⟩ := pairing_bound (k := 3) (m := 2) (by norm_num) (by norm_num) hK hμK
    (d := s) (by push_cast; linarith) (by push_cast; linarith) hμ (M := 5) (by norm_num) hA hF hFs
    hσ (β := β) (Cβ := Cb) (by linarith) (by push_cast; linarith) hCb (ε := (s + β - 4) / 4)
    (by linarith)
  have hq0 : 0 ≤ (2 : ℝ) ^ (-((s + β - 4) / 4)) := by positivity
  have hq1 : (2 : ℝ) ^ (-((s + β - 4) / 4)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h0 : Tendsto (fun l : ℕ => C * ((2 : ℝ) ^ (-((s + β - 4) / 4))) ^ l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
  refine squeeze_zero (fun l => vs_J_nonneg (by positivity) _ _) (fun l => ?_) h0
  refine (hC l).trans (le_of_eq ?_)
  rw [← vs_geom]
  congr 2
  push_cast
  ring

/-- **Lemma 9.1.** For `3 < s < 7/2` and almost every matrix: if the projected test has correlation
exponent `β` with `s + β > 4`, it has every correlation exponent below `2s - 5`. -/
theorem varying_source {K : Set (Z 3 2)} (hK : IsCompact K) {s : ℝ} (h3 : 3 < s) (h4 : s < 7 / 2) :
    ∀ᵐ A : Mat 3 2, ∀ (σ : Measure (Z 3 2)) (F : Set (Z 3 2)), IsFiniteMeasure σ → IsCompact F →
      F ⊆ sing A K → σ Fᶜ = 0 → Frost σ s 1 → ∀ β : ℝ, 4 - s < β → β ≤ 2 →
        (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → gE t (σ.map (PA A)) (σ.map (PA A)) ≤ C * t ^ β) →
          ∀ β' : ℝ, β' < 2 * s - 5 → ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
            gE t (σ.map (PA A)) (σ.map (PA A)) ≤ C * t ^ β' := by
  obtain ⟨C, hC, hρ⟩ := exists_varying hK (s := s) (by linarith) (by linarith)
  choose ρ hfin hρK hdom hm h1 h2 using hρ
  have hsrc : ∀ i, Src s C i (ρ i) := fun i => ⟨hm i, h1 i, h2 i⟩
  have hFr : ∀ i, Frost (ρ i) s (C * ((2 : ℝ) ^ i) ^ 5) := fun i =>
    vs_frost (by linarith) hC (hsrc i)
  have hgood : ∀ᵐ A : Mat 3 2, ∀ i, GoodSource 5 (ρ i) s A := ae_all_iff.2 fun i => by
    haveI := hfin i
    exact ae_goodSource (k := 3) (m := 2) (by norm_num) (by norm_num) (d := s)
      (by push_cast; linarith) (hFr i) 5 (by norm_num)
  have hSE : ∀ᵐ A : Mat 3 2, ∀ n : ℕ, ∃ CA : ℝ, 0 ≤ CA ∧ ∀ i l : ℕ, i ≤ l →
      SE 1 ((2 : ℝ)⁻¹ ^ l) ((ρ i).map (PA A)) ≤ CA * (2 : ℝ) ^
        ((i : ℝ) * (5 - s + 1 / ((n : ℝ) + 1)) - (l : ℝ) * (s - 2 - 1 / ((n : ℝ) + 1))) :=
    ae_all_iff.2 fun n => vs_ae_SE (by linarith) (by linarith) hC (by positivity) ρ hfin hsrc
  filter_upwards [hgood, hSE] with A hA hB
  intro σ F hσf hF hFs hσ hσF β hβ hβ2 hP β' hβ'
  have hσK : σ Kᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 fun z hz => (hFs hz).1) hσ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt
    (show 0 < min ((2 * s - 5 - β') / 2) (min (s - 3) (s + β - 4)) from
      lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  obtain ⟨CA, hCA, hB'⟩ := hB n
  have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hεd] at hn hB' hε
  have hn1 := lt_min_iff.1 hn
  have hn2 := lt_min_iff.1 hn1.2
  refine vs_iter (P := fun b => ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    gE t (σ.map (PA A)) (σ.map (PA A)) ≤ C * t ^ b) h4 hε hn2.1 (by linarith [hn2.2]) hβ2
    (by linarith [hn1.1]) hP ?_ ?_
  · intro b hb hb2 hPb
    exact vs_step hε hn2.1 hCA hfin (fun i q => hdom i σ hσf hσK hσF q) hB' hb
      (fun i => by
        haveI := hfin i
        exact vs_lim hK h3 h4 (hρK i) (hFr i) (hA i) hF hFs hσ (by linarith) hb2 hPb) hPb
  · rintro b b' hbb ⟨C', hC'⟩
    refine ⟨|C'|, fun t ht ht1 => (hC' t ht ht1).trans ?_⟩
    calc C' * t ^ b ≤ |C'| * t ^ b := mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity)
      _ ≤ |C'| * t ^ b' := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge ht ht1 hbb) (abs_nonneg _)

end KPlane
