-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.ScaleDefs
public import KPlaneVisibility.DirGeom

/-!
# Two planes: aligned pairs and a new matrix

The lower bound in the count of Section 9.6.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

/-! ### Elementary lemmas -/

open Classical in
/-- The indicator of a proposition. -/
private noncomputable def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0

private lemma ind_true {p : Prop} (h : p) : ind p = 1 := by unfold ind; exact if_pos h

private lemma ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; exact if_neg h

private lemma ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases h : p
  · rw [ind_true h]
  · rw [ind_false h]; exact zero_le_one

private lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]; simp

private lemma pf_cancel {u v w : ℝ} {M : ℝ≥0∞} (h : ENNReal.ofReal u ≤ M + ENNReal.ofReal v)
    (hv : 0 ≤ v) (hw : w + v ≤ u) : ENNReal.ofReal w ≤ M := by
  by_cases hM : M = ∞
  · rw [hM]; exact le_top
  · rw [← ENNReal.ofReal_toReal hM] at h ⊢
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hv,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hv)] at h
    exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma pf_quad {g I : ℝ≥0∞} {lam : ℝ} (hl : 0 < lam) (hg : g ≠ ∞)
    (h : g * g ≤ I + g * ENNReal.ofReal (lam / 4)) :
    ENNReal.ofReal lam * g ≤ I + ENNReal.ofReal (lam ^ 2) := by
  by_cases hI : I = ∞
  · rw [hI, top_add]; exact le_top
  · rw [← ENNReal.ofReal_toReal hI, ← ENNReal.ofReal_toReal hg] at h ⊢
    have hG : 0 ≤ g.toReal := ENNReal.toReal_nonneg
    have hP : 0 ≤ I.toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_add hP (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_add hP (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (g.toReal - lam), mul_nonneg hl.le hG]

private lemma pf_cells {ι κ : Type*} [DecidableEq κ] (X : Finset ι) (a : ι → ℝ)
    (ha : ∀ x, 0 ≤ a x) (c : ι → κ) (I : Finset κ) (hI : ∀ x ∈ X, a x ≠ 0 → c x ∈ I) (t : ℝ) :
    2 * t * ∑ x ∈ X, a x ≤
      ∑ x ∈ X, ∑ y ∈ X, (if c x = c y then a x * a y else 0) + (I.card : ℝ) * t ^ 2 := by
  classical
  have e1 : ∑ x ∈ X, a x = ∑ k ∈ I, ∑ x ∈ X, (if c x = k then a x else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_ite_eq]
    by_cases h : a x = 0
    · simp [h]
    · rw [if_pos (hI x hx h)]
  have e2 : ∑ k ∈ I, (∑ x ∈ X, (if c x = k then a x else 0)) ^ 2 ≤
      ∑ x ∈ X, ∑ y ∈ X, (if c x = c y then a x * a y else 0) := by
    have e3 : ∀ k ∈ I, (∑ x ∈ X, (if c x = k then a x else 0)) ^ 2 =
        ∑ x ∈ X, ∑ y ∈ X, (if c x = k then (if c x = c y then a x * a y else 0) else 0) := by
      intro k _
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h1 : c x = k
      · by_cases h2 : c y = k
        · simp [h1, h2]
        · have h3 : ¬ k = c y := fun h ↦ h2 h.symm
          simp [h1, h2, h3]
      · simp [h1]
    rw [Finset.sum_congr rfl e3, Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [Finset.sum_ite_eq]
    have h0 : (0 : ℝ) ≤ if c x = c y then a x * a y else 0 := by
      split_ifs
      · exact mul_nonneg (ha x) (ha y)
      · exact le_rfl
    by_cases h : c x ∈ I
    · rw [if_pos h]
    · rw [if_neg h]; exact h0
  have e4 : ∑ k ∈ I, 2 * t * (∑ x ∈ X, (if c x = k then a x else 0)) ≤
      ∑ k ∈ I, ((∑ x ∈ X, (if c x = k then a x else 0)) ^ 2 + t ^ 2) :=
    Finset.sum_le_sum fun k _ ↦ by
      nlinarith [sq_nonneg ((∑ x ∈ X, (if c x = k then a x else 0)) - t)]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← e1] at e4
  linarith

private lemma pf_floor {u v r δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : r / δ + 1 ≤ m) (h : |v - u| ≤ r) :
    ⌊u / δ⌋ ∈ Finset.Icc (⌊v / δ⌋ - (m : ℤ)) (⌊v / δ⌋ + m) := by
  have h1 : |v / δ - u / δ| ≤ r / δ := by
    rw [← sub_div, abs_div, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right h hδ.le
  have h2 := abs_le.1 h1
  have a1 := Int.floor_le (u / δ)
  have a2 := Int.lt_floor_add_one (u / δ)
  have a3 := Int.floor_le (v / δ)
  have a4 := Int.lt_floor_add_one (v / δ)
  rw [Finset.mem_Icc]
  constructor
  · have : ((⌊v / δ⌋ - (m : ℤ) : ℤ) : ℝ) < ((⌊u / δ⌋ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [h2.1, h2.2]
    have := Int.cast_lt.1 this
    omega
  · have : ((⌊u / δ⌋ : ℤ) : ℝ) < ((⌊v / δ⌋ + (m : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast; linarith [h2.1, h2.2]
    have := Int.cast_lt.1 this
    omega

private lemma pf_count {ι : Type*} (X : Finset ι) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : ∑ x ∈ X, f x ≤ 1) (T : ι → Fin 3 → ℝ) (S : Finset ι) {δ r μ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (hm : r / δ + 1 ≤ m) (P : ι → ι → Prop)
    (hP : ∀ x y, P x y → ∀ i, |T y i - T x i| ≤ r)
    (hμ : ∀ x ∈ S, ∃ Y : Finset ι, Y ⊆ X ∧ (∀ y ∈ Y, P x y) ∧ μ ≤ ∑ y ∈ Y, f y) :
    μ * ((S.image fun x i ↦ ⌊T x i / δ⌋).card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, _⟩
  · simp only [Finset.image_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  haveI : Nonempty ι := ⟨x0⟩
  set c : ι → Fin 3 → ℤ := fun x i ↦ ⌊T x i / δ⌋ with hc
  have hr : ∀ k ∈ S.image c, ∃ x ∈ S, c x = k := fun k hk ↦ by simpa using hk
  choose! rep hrS hrc using hr
  have h1 : ∀ k ∈ S.image c, μ ≤ ∑ y ∈ X, (if P (rep k) y then f y else 0) := by
    intro k hk
    obtain ⟨Y, hY, hYP, hYm⟩ := hμ (rep k) (hrS k hk)
    refine hYm.trans ?_
    calc ∑ y ∈ Y, f y = ∑ y ∈ Y, (if P (rep k) y then f y else 0) :=
          Finset.sum_congr rfl fun y hy ↦ (if_pos (hYP y hy)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hY fun y _ _ ↦ by
          split_ifs
          · exact hf y
          · exact le_rfl
  have h2 : ∀ y ∈ X, ∑ k ∈ S.image c, (if P (rep k) y then f y else 0) ≤
      f y * (2 * (m : ℝ) + 1) ^ 3 := by
    intro y _
    have hsub : (S.image c).filter (fun k ↦ P (rep k) y) ⊆
        Fintype.piFinset fun i ↦ Finset.Icc (c y i - (m : ℤ)) (c y i + m) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Fintype.mem_piFinset]
      intro i
      have h := pf_floor hδ hm (hP _ _ hk.2 i)
      have e : k i = ⌊T (rep k) i / δ⌋ := by rw [← congrFun (hrc k hk.1) i]
      rw [e]
      exact h
    have hcard := Finset.card_le_card hsub
    have hc2 : (Fintype.piFinset fun i : Fin 3 ↦ Finset.Icc (c y i - (m : ℤ)) (c y i + m)).card =
        (2 * m + 1) ^ 3 := by
      rw [Fintype.card_piFinset]
      have : ∀ i : Fin 3, (Finset.Icc (c y i - (m : ℤ)) (c y i + m)).card = 2 * m + 1 := by
        intro i
        rw [Int.card_Icc]
        omega
      simp [this]
    rw [hc2] at hcard
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hf y)
    exact_mod_cast hcard
  calc μ * ((S.image c).card : ℝ) = ∑ k ∈ S.image c, μ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ S.image c, ∑ y ∈ X, (if P (rep k) y then f y else 0) := Finset.sum_le_sum h1
    _ = ∑ y ∈ X, ∑ k ∈ S.image c, (if P (rep k) y then f y else 0) := Finset.sum_comm
    _ ≤ ∑ y ∈ X, f y * (2 * (m : ℝ) + 1) ^ 3 := Finset.sum_le_sum h2
    _ = (∑ y ∈ X, f y) * (2 * (m : ℝ) + 1) ^ 3 := by rw [Finset.sum_mul]
    _ ≤ 1 * (2 * (m : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := one_mul _

/-- The pigeonhole over finitely many scales. -/
private lemma pf_pigeon {J : ℕ} {e : ℕ → ℝ≥0∞} {T : ℝ≥0∞} {u v B : ℝ}
    (h : ENNReal.ofReal u ≤ T + ∑ j ∈ Finset.range J, e j) (hT : T ≤ ENNReal.ofReal v) (hv : 0 ≤ v)
    (hB : 0 ≤ B) (hJ : J * B + v < u) : ∃ j < J, ENNReal.ofReal B ≤ e j := by
  by_contra hc
  have hc' : ∀ j < J, e j < ENNReal.ofReal B := fun j hj ↦ by
    by_contra h'
    exact hc ⟨j, hj, not_lt.1 h'⟩
  have h1 : ∑ j ∈ Finset.range J, e j ≤ ENNReal.ofReal (J * B) := by
    calc ∑ j ∈ Finset.range J, e j ≤ ∑ j ∈ Finset.range J, ENNReal.ofReal B :=
          Finset.sum_le_sum fun j hj ↦ (hc' j (Finset.mem_range.1 hj)).le
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_natCast]
  have h2 : ENNReal.ofReal u ≤ ENNReal.ofReal (v + J * B) := by
    rw [ENNReal.ofReal_add hv (by positivity)]
    exact h.trans (add_le_add hT h1)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith

/-- Dyadic scales. -/
private lemma pf_dyad {r d : ℝ} (hr : 0 < r) (hd : r ≤ d) :
    ∃ n : ℕ, (2 : ℝ) ^ n * r ≤ d ∧ d ≤ 2 * ((2 : ℝ) ^ n * r) := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near ((one_le_div hr).2 hd) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n, (le_div_iff₀ hr).1 h1, ?_⟩
  have h3 := (div_lt_iff₀ hr).1 h2
  rw [pow_succ] at h3
  linarith

private lemma pf_two64 : ((ENNReal.ofReal (1 - -1)) ^ 3) ^ 2 ≤ (64 : ℝ≥0∞) := by
  rw [show (1 - -1 : ℝ) = 2 by norm_num, ENNReal.ofReal_ofNat]
  norm_num

/-- The geometry of a small tube. -/
private lemma pf_geo {d0 d1 d2 e0 e1 w0 w1 q a0 b0 a1 b1 h τ D : ℝ}
    (hw0 : |w0| ≤ 1) (hw1 : |w1| ≤ 1) (hq : |q| ≤ 1)
    (ha0 : |a0| ≤ 3) (hb0 : |b0| ≤ 2) (ha1 : |a1| ≤ 3) (hb1 : |b1| ≤ 2)
    (h1 : |d2 - d0 * w1 - (d1 - d0 * w0) * q| ≤ h) (h2 : |e0 - d0 * a0 - (d1 - d0 * w0) * b0| ≤ h)
    (h3 : |e1 - d0 * a1 - (d1 - d0 * w0) * b1| ≤ h) (hD : |d1 - d0 * w0| ≤ τ * D)
    (hτ : τ ≤ 1 / 16) (hh : 16 * h ≤ D) (hD0 : 0 < D)
    (hn : ∀ s : ℝ, 0 ≤ s → |d0| ≤ s → |d1| ≤ s → |d2| ≤ s → |e0| ≤ s → |e1| ≤ s → D ≤ 2 * s) :
    D ≤ 10 * |d0| := by
  set u := |d0| with hu
  have hu0 : 0 ≤ u := abs_nonneg _
  have hh0 : 0 ≤ h := (abs_nonneg _).trans h1
  have hΔ : |d1 - d0 * w0| ≤ D / 16 := hD.trans (by nlinarith)
  have m1 : ∀ {p B : ℝ}, |p| ≤ B → |d0 * p| ≤ u * B := fun {p B} hp ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp hu0
  have m2 : ∀ {p B : ℝ}, 0 ≤ B → |p| ≤ B → |(d1 - d0 * w0) * p| ≤ D / 16 * B := fun {p B} hB hp ↦ by
    rw [abs_mul]; exact mul_le_mul hΔ hp (abs_nonneg _) (by linarith)
  have k0 := abs_le.1 (m1 hw0)
  have k1 := abs_le.1 (m1 hw1)
  have k2 := abs_le.1 (m1 ha0)
  have k3 := abs_le.1 (m1 ha1)
  have l1 := abs_le.1 (m2 zero_le_one hq)
  have l2 := abs_le.1 (m2 zero_le_two hb0)
  have l3 := abs_le.1 (m2 zero_le_two hb1)
  have hΔ' := abs_le.1 hΔ
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have h3' := abs_le.1 h3
  have := hn (3 * u + D / 8 + h) (by linarith) (by linarith)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  linarith

/-! ### Objects of the proof -/

/-- A matrix, a direction and two planes through its line. -/
private abbrev Om : Type := Mat 3 2 × E 2 × E 1 × E 1

/-- The quotient by the plane over `(1, w)` and `(0, 1, q)`. -/
private noncomputable def TT (A : Mat 3 2) (w : E 2) (q : E 1) (z : Z 3 2) : Z 1 2 :=
  quot q (slope (tailC A) q) (quot w (slope A w) z)

/-- The mass as an extended nonnegative number. -/
private noncomputable def Fe (f : Z 3 2 → Mat 3 2 → ℝ) (x : Z 3 2) (A : Mat 3 2) : ℝ≥0∞ :=
  ENNReal.ofReal (f x A)

/-- Both planes are selected at `x`, and they are transversal. -/
private def Fl (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)) (h η : ℝ) (x : Z 3 2) (t : Om) : Prop :=
  (t.1, t.2.1, t.2.2.1) ∈ G x ∧ (t.1, t.2.1, t.2.2.2) ∈ G x ∧
    h ^ η / 8000 ≤ |t.2.2.1 0 - t.2.2.2 0|

/-- Pairs of selected points that are close in the quotient by the first plane. -/
private def Ba (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)) (h η : ℝ) (x y : Z 3 2) (t : Om) : Prop :=
  Fl G h η x t ∧ Fl G h η y t ∧ ‖TT t.1 t.2.1 t.2.2.1 (y - x)‖ ≤ h

/-- The component of `z` along the second basis vector of the plane. -/
private noncomputable def De (z : Z 3 2) (t : Om) : ℝ := |z.1 1 - z.1 0 * t.2.1 0|

/-- Pairs at distance about `ρ` with a large second component. -/
private def Ps (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)) (h η ρ τ : ℝ) (x y : Z 3 2) (t : Om) :
    Prop :=
  Ba G h η x y t ∧ ρ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ 2 * ρ ∧ τ * ρ ≤ De (y - x) t

/-- The integral over the pairs that satisfy a condition. -/
private noncomputable def PI (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
    (Φ : Z 3 2 → Z 3 2 → Om → Prop) : ℝ≥0∞ :=
  ∑ x ∈ X, ∑ y ∈ X, ∫⁻ t : Om, Fe f x t.1 * Fe f y t.1 * ind (Φ x y t)
/-! ### Measurability -/

private lemma pf_mE {n : ℕ} (i : Fin n) : Measurable fun x : E n ↦ x i :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))

private lemma pf_mslope {l m : ℕ} :
    Measurable fun p : Mat (l + 1) m × E l ↦ slope p.1 p.2 := by
  unfold slope
  refine (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  refine (Measurable.eval_matrix measurable_fst).add
    (Finset.measurable_fun_sum _ fun j _ ↦ ?_)
  exact (Measurable.eval_matrix measurable_fst).mul ((pf_mE j).comp measurable_snd)

private lemma pf_mtail {l m : ℕ} : Measurable fun A : Mat (l + 1) m ↦ tailC A :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    Measurable.eval_matrix (M := fun A : Mat (l + 1) m ↦ A) measurable_id

private lemma pf_mTT (z : Z 3 2) : Measurable fun t : Om ↦ TT t.1 t.2.1 t.2.2.1 z := by
  have m1 : Measurable fun t : Om ↦ t.1 := measurable_fst
  have m2 : Measurable fun t : Om ↦ t.2.1 := measurable_fst.comp measurable_snd
  have m3 : Measurable fun t : Om ↦ t.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have s1 : Measurable fun t : Om ↦ slope t.1 t.2.1 := pf_mslope.comp (m1.prodMk m2)
  have s2 : Measurable fun t : Om ↦ slope (tailC t.1) t.2.2.1 :=
    pf_mslope.comp ((pf_mtail.comp m1).prodMk m3)
  have q1 : Measurable fun t : Om ↦ quot t.2.1 (slope t.1 t.2.1) z :=
    measurable_quot.comp ((m2.prodMk s1).prodMk measurable_const)
  exact measurable_quot.comp ((m3.prodMk s2).prodMk q1)

private lemma pf_mFl {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)} {h η : ℝ} {x : Z 3 2}
    (hG : MeasurableSet (G x)) : MeasurableSet {t : Om | Fl G h η x t} := by
  have m1 : Measurable fun t : Om ↦ t.1 := measurable_fst
  have m2 : Measurable fun t : Om ↦ t.2.1 := measurable_fst.comp measurable_snd
  have m3 : Measurable fun t : Om ↦ t.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have m4 : Measurable fun t : Om ↦ t.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have k1 : MeasurableSet {t : Om | (t.1, t.2.1, t.2.2.1) ∈ G x} := (m1.prodMk (m2.prodMk m3)) hG
  have k2 : MeasurableSet {t : Om | (t.1, t.2.1, t.2.2.2) ∈ G x} := (m1.prodMk (m2.prodMk m4)) hG
  have k3 : MeasurableSet {t : Om | h ^ η / 8000 ≤ |t.2.2.1 0 - t.2.2.2 0|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (((pf_mE 0).comp m3).sub ((pf_mE 0).comp m4)))
  exact k1.inter (k2.inter k3)

private lemma pf_mBa {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)} {h η : ℝ} {x y : Z 3 2}
    (hx : MeasurableSet (G x)) (hy : MeasurableSet (G y)) :
    MeasurableSet {t : Om | Ba G h η x y t} := by
  have k3 : MeasurableSet {t : Om | ‖TT t.1 t.2.1 t.2.2.1 (y - x)‖ ≤ h} :=
    measurableSet_le (continuous_norm.measurable.comp (pf_mTT (y - x))) measurable_const
  exact (pf_mFl hx).inter ((pf_mFl hy).inter k3)

private lemma pf_mDe (z : Z 3 2) : Measurable fun t : Om ↦ De z t := by
  have m2 : Measurable fun t : Om ↦ t.2.1 := measurable_fst.comp measurable_snd
  exact continuous_abs.measurable.comp
    (measurable_const.sub (measurable_const.mul ((pf_mE 0).comp m2)))

private lemma measurable_ind {α : Type*} [MeasurableSpace α] {p : α → Prop}
    (h : MeasurableSet {a | p a}) : Measurable fun a ↦ ind (p a) := by
  classical
  have e : (fun a ↦ ind (p a)) = fun a ↦ if p a then (1 : ℝ≥0∞) else 0 := by
    funext a
    by_cases ha : p a
    · rw [ind_true ha, if_pos ha]
    · rw [ind_false ha, if_neg ha]
  rw [e]
  exact Measurable.ite h measurable_const measurable_const

private lemma lintegral_ind {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : α → Prop}
    (h : MeasurableSet {a | p a}) (c : ℝ≥0∞) : ∫⁻ a, c * ind (p a) ∂μ = c * μ {a | p a} := by
  classical
  rw [lintegral_const_mul c (measurable_ind h)]
  congr 1
  have e : (fun a ↦ ind (p a)) = Set.indicator {a | p a} (1 : α → ℝ≥0∞) := by
    funext a
    by_cases ha : p a
    · rw [ind_true ha, Set.indicator_of_mem (show a ∈ {a | p a} from ha)]; rfl
    · rw [ind_false ha, Set.indicator_of_notMem (show a ∉ {a | p a} from ha)]
  rw [e, lintegral_indicator_one h]

private lemma lintegral_indS {α : Type*} [MeasurableSpace α] (μ : Measure α) {S : Set α}
    (hS : MeasurableSet S) (c : ℝ≥0∞) : ∫⁻ a, c * ind (a ∈ S) ∂μ = c * μ S :=
  lintegral_ind μ (p := fun a ↦ a ∈ S) hS c

/-! ### The pair integral -/

private lemma pf_mterm {f : Z 3 2 → Mat 3 2 → ℝ} (hm : ∀ x, Measurable (f x)) {x y : Z 3 2}
    {p : Om → Prop} (hp : MeasurableSet {t | p t}) :
    Measurable fun t : Om ↦ Fe f x t.1 * Fe f y t.1 * ind (p t) :=
  (((hm x).comp measurable_fst).ennreal_ofReal.mul
    ((hm y).comp measurable_fst).ennreal_ofReal).mul (measurable_ind hp)

private lemma PI_or {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ} (hm : ∀ x, Measurable (f x))
    {Φ Φ₁ Φ₂ : Z 3 2 → Z 3 2 → Om → Prop}
    (h : ∀ x ∈ X, ∀ y ∈ X, ∀ t, Φ x y t → Φ₁ x y t ∨ Φ₂ x y t)
    (h1 : ∀ x ∈ X, ∀ y ∈ X, MeasurableSet {t | Φ₁ x y t}) :
    PI X f Φ ≤ PI X f Φ₁ + PI X f Φ₂ := by
  unfold PI
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  rw [← lintegral_add_left (pf_mterm hm (h1 x hx y hy))]
  refine lintegral_mono fun t ↦ ?_
  show Fe f x t.1 * Fe f y t.1 * ind (Φ x y t) ≤
    Fe f x t.1 * Fe f y t.1 * ind (Φ₁ x y t) + Fe f x t.1 * Fe f y t.1 * ind (Φ₂ x y t)
  rw [← mul_add]
  refine mul_le_mul' le_rfl ?_
  by_cases ht : Φ x y t
  · rcases h x hx y hy t ht with h' | h'
    · rw [ind_true ht, ind_true h']; exact le_self_add
    · rw [ind_true ht, ind_true h']; exact le_add_self
  · rw [ind_false ht]; simp

private lemma PI_ex {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ} (hm : ∀ x, Measurable (f x))
    (Ψ : ℕ → Z 3 2 → Z 3 2 → Om → Prop)
    (h1 : ∀ j, ∀ x ∈ X, ∀ y ∈ X, MeasurableSet {t | Ψ j x y t}) (J : ℕ) :
    PI X f (fun x y t ↦ ∃ j < J, Ψ j x y t) ≤ ∑ j ∈ Finset.range J, PI X f (Ψ j) := by
  induction J with
  | zero =>
    have e : PI X f (fun x y t ↦ ∃ j < 0, Ψ j x y t) = 0 := by
      unfold PI
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      have : ∀ t : Om, Fe f x t.1 * Fe f y t.1 * ind (∃ j < 0, Ψ j x y t) = 0 := by
        intro t
        rw [ind_false (by rintro ⟨j, hj, _⟩; exact Nat.not_lt_zero j hj), mul_zero]
      simp only [this, lintegral_zero]
    rw [e]
    simp
  | succ J ih =>
    rw [Finset.sum_range_succ, add_comm (∑ j ∈ Finset.range J, PI X f (Ψ j))]
    refine (PI_or hm (Φ₁ := Ψ J) (Φ₂ := fun x y t ↦ ∃ j < J, Ψ j x y t) ?_ (h1 J)).trans
      (add_le_add le_rfl ih)
    rintro x _ y _ t ⟨j, hj, ht⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | h'
    · exact Or.inr ⟨j, h', ht⟩
    · subst h'; exact Or.inl ht

/-! ### Coordinates of the quotient -/

private lemma pf_sl1 (A : Mat 3 2) (w : E 2) (i : Fin 2) :
    slope A w i = A i 0 + (A i 1 * w 0 + A i 2 * w 1) := by
  have h : slope A w i = A i 0 + ∑ j : Fin 2, A i j.succ * w j := rfl
  rw [h, Fin.sum_univ_two]
  rfl

private lemma pf_sl2 (A : Mat 3 2) (q : E 1) (i : Fin 2) :
    slope (tailC A) q i = A i 1 + A i 2 * q 0 := by
  have h : slope (tailC A) q i = tailC A i 0 + ∑ j : Fin 1, tailC A i j.succ * q j := rfl
  rw [h, Fin.sum_univ_one]
  rfl

private lemma pf_TT1 (A : Mat 3 2) (w : E 2) (q : E 1) (z : Z 3 2) :
    (TT A w q z).1 0 = z.1 2 - z.1 0 * w 1 - (z.1 1 - z.1 0 * w 0) * q 0 := rfl

private lemma pf_TT2 (A : Mat 3 2) (w : E 2) (q : E 1) (z : Z 3 2) (i : Fin 2) :
    (TT A w q z).2 i =
      z.2 i - z.1 0 * slope A w i - (z.1 1 - z.1 0 * w 0) * slope (tailC A) q i := rfl

private lemma pf_PAi (A : Mat 3 2) (z : Z 3 2) (i : Fin 2) :
    PA A z i = z.2 i - (A i 0 * z.1 0 + A i 1 * z.1 1 + A i 2 * z.1 2) := by
  have h : PA A z i = z.2 i - ∑ j : Fin 3, A i j * z.1 j := by
    first
      | rfl
      | simp [PA, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [h, Fin.sum_univ_three]

private lemma pf_nE {n : ℕ} (hn : n ≤ 4) {v : E n} {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, |v i| ≤ s) :
    ‖v‖ ≤ 2 * s := by
  have h1 : ‖v‖ ^ 2 ≤ (2 * s) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin n, s ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have := abs_le.1 (h i)
          nlinarith
      _ = (n : ℝ) * s ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 4 * s ^ 2 := by
          have : (n : ℝ) ≤ 4 := by exact_mod_cast hn
          exact mul_le_mul_of_nonneg_right this (sq_nonneg s)
      _ = (2 * s) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).1 h1

private lemma pf_co {n : ℕ} (v : E n) (i : Fin n) : |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at h

private lemma pf_co1 {k m : ℕ} (z : Z k m) (i : Fin k) : |z.1 i| ≤ ‖z‖ :=
  (pf_co z.1 i).trans (norm_fst_le z)

private lemma pf_co2 {k m : ℕ} (z : Z k m) (i : Fin m) : |z.2 i| ≤ ‖z‖ :=
  (pf_co z.2 i).trans (norm_snd_le z)

private lemma pf_PA {A : Mat 3 2} (hA : A ∈ box 3 2 1) {w : E 2} {q : E 1} {z : Z 3 2} {h : ℝ}
    (ht : ‖TT A w q z‖ ≤ h) : ‖PA A z‖ ≤ 4 * h := by
  have hh : 0 ≤ h := (norm_nonneg _).trans ht
  have k : ∀ i, |PA A z i| ≤ 2 * h := by
    intro i
    have e : PA A z i = (TT A w q z).2 i - A i 2 * (TT A w q z).1 0 := by
      rw [pf_PAi, pf_TT1, pf_TT2, pf_sl1, pf_sl2]
      ring
    have k1 := (pf_co2 (TT A w q z) i).trans ht
    have k2 := (pf_co1 (TT A w q z) 0).trans ht
    have k3 : |A i 2 * (TT A w q z).1 0| ≤ 1 * h := by
      rw [abs_mul]
      exact mul_le_mul (hA i 2) k2 (abs_nonneg _) zero_le_one
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  exact (pf_nE (by norm_num) (by linarith) k).trans (by linarith)

/-! ### Volumes and sums -/

private lemma ind_ne_top (p : Prop) : ind p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (ind_le_one p)

private lemma pf_mwbox (n : ℕ) : MeasurableSet (wbox n) := by
  have h : wbox n = ⋂ i : Fin n, {w : E n | |w i| ≤ 1} := by ext w; simp [wbox]
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (continuous_abs.measurable.comp (pf_mE i)) measurable_const

private lemma pf_mbox : MeasurableSet (box 3 2 1) := by
  have h : box 3 2 1 = ⋂ i : Fin 2, ⋂ j : Fin 3, {A : Mat 3 2 | |A i j| ≤ 1} := by
    ext A; simp [box]
  rw [h]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_le (continuous_abs.measurable.comp (Measurable.eval_matrix measurable_id))
      measurable_const

private lemma pf_vbox : (volume : Measure (Mat 3 2)) (box 3 2 1) ≤ 64 := by
  have h : (volume : Measure (Fin 2 → Fin 3 → ℝ))
      (Set.pi univ fun _ ↦ Set.pi univ fun _ ↦ Icc (-1 : ℝ) 1) ≤ 64 := by
    rw [volume_pi_pi]
    simp only [volume_pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pf_two64
  refine le_trans (measure_mono (μ := (volume : Measure (Fin 2 → Fin 3 → ℝ))) ?_) h
  intro A hA i _ j _
  exact abs_le.1 (hA i j)

private lemma pf_vE {n : ℕ} (a b : ℝ) :
    (volume : Measure (E n)) {w | ∀ i, w i ∈ Icc a b} = ENNReal.ofReal (b - a) ^ n := by
  have hp := PiLp.volume_preserving_ofLp (Fin n)
  have e : {w : E n | ∀ i, w i ∈ Icc a b} =
      (WithLp.ofLp : E n → Fin n → ℝ) ⁻¹' (Set.pi univ fun _ ↦ Icc a b) := by
    ext w
    exact ⟨fun hw i _ ↦ hw i, fun hw i ↦ hw i (Set.mem_univ i)⟩
  rw [e, hp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp

private lemma pf_wbox_eq (n : ℕ) : wbox n = {w : E n | ∀ i, w i ∈ Icc (-1 : ℝ) 1} := by
  ext w; simp [wbox, abs_le]

private lemma pf_vw2 : (volume : Measure (E 2)) (wbox 2) = 4 := by
  rw [pf_wbox_eq, pf_vE, show (1 - -1 : ℝ) = 2 by norm_num, ENNReal.ofReal_ofNat]
  norm_num

private lemma pf_vw1 : (volume : Measure (E 1)) (wbox 1) = 2 := by
  rw [pf_wbox_eq, pf_vE, show (1 - -1 : ℝ) = 2 by norm_num, ENNReal.ofReal_ofNat]
  norm_num

/-- The interval of radius `s` in the line. -/
private lemma pf_vI (m s : ℝ) :
    (volume : Measure (E 1)) {q | |q 0 - m| ≤ s} ≤ ENNReal.ofReal (2 * s) := by
  have h := pf_vE (n := 1) (m - s) (m + s)
  rw [pow_one, show m + s - (m - s) = 2 * s by ring] at h
  rw [← h]
  refine measure_mono fun q hq i ↦ ?_
  have h1 := abs_le.1 (show |q 0 - m| ≤ s from hq)
  rw [Subsingleton.elim i 0]
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

private lemma pf_mI (m s : ℝ) : MeasurableSet {q : E 1 | |q 0 - m| ≤ s} :=
  measurableSet_le (continuous_abs.measurable.comp ((pf_mE 0).sub measurable_const)) measurable_const

/-- The parameters in the chart. -/
private def La : Set Om := box 3 2 1 ×ˢ (wbox 2 ×ˢ (wbox 1 ×ˢ wbox 1))

private lemma pf_mLa : MeasurableSet La :=
  pf_mbox.prod ((pf_mwbox 2).prod ((pf_mwbox 1).prod (pf_mwbox 1)))

private lemma pf_prod4 (B : Set (Mat 3 2)) (W : Set (E 2)) (U V : Set (E 1)) :
    (volume : Measure Om) (B ×ˢ (W ×ˢ (U ×ˢ V))) =
      volume B * (volume W * (volume U * volume V)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.volume_eq_prod, Measure.prod_prod]

private lemma pf_vLa : (volume : Measure Om) La ≤ 1024 := by
  unfold La
  rw [pf_prod4, pf_vw2, pf_vw1]
  calc volume (box 3 2 1) * (4 * (2 * 2)) ≤ (64 : ℝ≥0∞) * (4 * (2 * 2)) :=
        mul_le_mul' pf_vbox le_rfl
    _ = 1024 := by norm_num

private lemma pf_sum_int {ι α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Finset ι)
    (F : ι → α → ℝ≥0∞) : ∑ i ∈ S, ∫⁻ a, F i a ∂μ ≤ ∫⁻ a, ∑ i ∈ S, F i a ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

private lemma pf_PI_int (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
    (Φ : Z 3 2 → Z 3 2 → Om → Prop) :
    PI X f Φ ≤ ∫⁻ t : Om, ∑ x ∈ X, ∑ y ∈ X, Fe f x t.1 * Fe f y t.1 * ind (Φ x y t) := by
  unfold PI
  exact (Finset.sum_le_sum fun x _ ↦ pf_sum_int _ X _).trans (pf_sum_int _ X _)

private lemma pf_inner {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ} (hf : ∀ x A, 0 ≤ f x A)
    {A : Mat 3 2} {P Q : Z 3 2 → Prop} [DecidablePred Q] {B : ℝ}
    (hB : ∑ y ∈ X with Q y, f y A ≤ B) (h : ∀ y ∈ X, P y → Q y) :
    ∑ y ∈ X, Fe f y A * ind (P y) ≤ ENNReal.ofReal B := by
  calc ∑ y ∈ X, Fe f y A * ind (P y) ≤ ∑ y ∈ X, (if Q y then Fe f y A else 0) := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        by_cases hp : P y
        · rw [ind_true hp, mul_one, if_pos (h y hy hp)]
        · rw [ind_false hp, mul_zero]; simp
    _ = ENNReal.ofReal (∑ y ∈ X with Q y, f y A) := by
        rw [← Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hf y A]
        rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal hB

section

variable {b a C l c₁ ε η R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
  {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)}

private lemma pf_one (H : PlaneScale b a C l c₁ ε η R h X f G) (A : Mat 3 2) :
    ∑ x ∈ X, Fe f x A ≤ 1 := by
  have e : ∑ x ∈ X, Fe f x A = ENNReal.ofReal (∑ x ∈ X, f x A) :=
    (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ H.nonneg x A).symm
  rw [e]
  exact ENNReal.ofReal_le_one.2 (H.mass A)

private lemma pf_Fe_zero (H : PlaneScale b a C l c₁ ε η R h X f G) (x : Z 3 2) {A : Mat 3 2}
    (hA : A ∉ box 3 2 1) : Fe f x A = 0 := by
  unfold Fe
  rw [H.chart x A hA, ENNReal.ofReal_zero]

private lemma pf_Fl_dir (H : PlaneScale b a C l c₁ ε η R h X f G) {x : Z 3 2} (hx : x ∈ X) {t : Om}
    (ht : Fl G h η x t) : t.2.1 ∈ wbox 2 ∧ t.2.2.1 ∈ wbox 1 ∧ t.2.2.2 ∈ wbox 1 :=
  ⟨(H.good_dir x hx _ ht.1).1, (H.good_dir x hx _ ht.1).2, (H.good_dir x hx _ ht.2.1).2⟩

/-- Outside the chart the integrands vanish. -/
private lemma pf_out (H : PlaneScale b a C l c₁ ε η R h X f G) {x : Z 3 2} (hx : x ∈ X) {t : Om}
    (ht : t ∉ La) {p : Prop} (hp : p → Fl G h η x t) : Fe f x t.1 * ind p = 0 := by
  by_cases h1 : p
  · have h2 := pf_Fl_dir H hx (hp h1)
    have h3 : t.1 ∉ box 3 2 1 := fun h ↦ ht ⟨h, h2.1, h2.2.1, h2.2.2⟩
    rw [pf_Fe_zero H x h3, zero_mul]
  · rw [ind_false h1, mul_zero]

private lemma pf_sum_mul (H : PlaneScale b a C l c₁ ε η R h X f G) (A : Mat 3 2)
    {Φ : Z 3 2 → Z 3 2 → Prop} {M : ℝ≥0∞} (h : ∀ x ∈ X, ∑ y ∈ X, Fe f y A * ind (Φ x y) ≤ M) :
    ∑ x ∈ X, ∑ y ∈ X, Fe f x A * Fe f y A * ind (Φ x y) ≤ M := by
  calc ∑ x ∈ X, ∑ y ∈ X, Fe f x A * Fe f y A * ind (Φ x y)
      = ∑ x ∈ X, Fe f x A * ∑ y ∈ X, Fe f y A * ind (Φ x y) := by
        simp_rw [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ x ∈ X, Fe f x A * M := Finset.sum_le_sum fun x hx ↦ mul_le_mul' le_rfl (h x hx)
    _ = (∑ x ∈ X, Fe f x A) * M := by rw [Finset.sum_mul]
    _ ≤ 1 * M := mul_le_mul' (pf_one H A) le_rfl
    _ = M := one_mul M

/-- A bound of the inner sum gives a bound of the pair integral. -/
private lemma pf_PI_box (H : PlaneScale b a C l c₁ ε η R h X f G)
    {Φ : Z 3 2 → Z 3 2 → Om → Prop} (hΦ : ∀ x y t, Φ x y t → Fl G h η x t) {M : ℝ≥0∞}
    (hM : ∀ t : Om, ∀ x ∈ X, ∑ y ∈ X, Fe f y t.1 * ind (Φ x y t) ≤ M) :
    PI X f Φ ≤ M * 1024 := by
  have k : ∀ t : Om, ∑ x ∈ X, ∑ y ∈ X, Fe f x t.1 * Fe f y t.1 * ind (Φ x y t) ≤
      M * ind (t ∈ La) := by
    intro t
    by_cases ht : t ∈ La
    · rw [ind_true ht, mul_one]
      exact pf_sum_mul H t.1 (Φ := fun x y ↦ Φ x y t) (hM t)
    · rw [ind_false ht, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_)
      rw [mul_right_comm, pf_out H hx ht (hΦ x y t), zero_mul]
  calc PI X f Φ ≤ _ := pf_PI_int X f Φ
    _ ≤ ∫⁻ t : Om, M * ind (t ∈ La) := lintegral_mono k
    _ = M * volume La := lintegral_indS volume pf_mLa M
    _ ≤ M * 1024 := mul_le_mul' le_rfl pf_vLa

end

/-- Iterated integrals over the parameters. -/
private lemma pf_iter {F : Om → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t = ∫⁻ A : Mat 3 2, ∫⁻ w : E 2, ∫⁻ p : E 1 × E 1, F (A, (w, p)) := by
  have e1 : ∫⁻ t, F t = ∫⁻ A : Mat 3 2, ∫⁻ u : E 2 × E 1 × E 1, F (A, u) :=
    lintegral_prod F hF.aemeasurable
  rw [e1]
  refine lintegral_congr fun A ↦ ?_
  exact lintegral_prod (fun u : E 2 × E 1 × E 1 ↦ F (A, u))
    (hF.comp measurable_prodMk_left).aemeasurable

/-! ### Real powers -/

private lemma pf_absorb {h ε M p q : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hM : 0 ≤ M)
    (hs : M * h ^ ε ≤ 1) (hpq : p + ε ≤ q) : M * h ^ q ≤ h ^ p := by
  have e1 : h ^ q ≤ h ^ p * h ^ ε := by
    rw [← Real.rpow_add hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh h1 hpq
  have e2 : 0 ≤ h ^ p := Real.rpow_nonneg hh.le p
  calc M * h ^ q ≤ M * (h ^ p * h ^ ε) := mul_le_mul_of_nonneg_left e1 hM
    _ = h ^ p * (M * h ^ ε) := by ring
    _ ≤ h ^ p * 1 := mul_le_mul_of_nonneg_left hs e2
    _ = h ^ p := mul_one _

private lemma pf_small {ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → M * h ^ ε ≤ 1 := by
  have hM0 : 0 < M := by linarith
  refine ⟨M⁻¹ ^ ε⁻¹, Real.rpow_pos_of_pos (inv_pos.2 hM0) _, fun h hh hlt ↦ ?_⟩
  have e1 : h ^ ε ≤ (M⁻¹ ^ ε⁻¹) ^ ε := Real.rpow_le_rpow hh.le hlt.le hε.le
  rw [← Real.rpow_mul (inv_pos.2 hM0).le, inv_mul_cancel₀ hε.ne', Real.rpow_one] at e1
  calc M * h ^ ε ≤ M * M⁻¹ := mul_le_mul_of_nonneg_left e1 hM0.le
    _ = 1 := mul_inv_cancel₀ hM0.ne'

/-- The number of dyadic scales is at most a small negative power of `h`. -/
private lemma pf_J {ε R : ℝ} (hε : 0 < ε) (hR : 10 ≤ R) : ∃ CJ : ℝ, 0 < CJ ∧
    ∀ h : ℝ, 0 < h → h < 1 → ∀ n : ℕ, (2 : ℝ) ^ n * h ^ (99 / 100 : ℝ) ≤ 2 * R →
      (n : ℝ) + 1 ≤ CJ * h ^ (-ε) := by
  have hb : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow one_lt_two hε
  have hb' : 0 < (2 : ℝ) ^ ε - 1 := by linarith
  have h4 : 0 < (4 * R) ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  refine ⟨(4 * R) ^ ε / ((2 : ℝ) ^ ε - 1), div_pos h4 hb', fun h hh h1 n hn ↦ ?_⟩
  have e1 : h ≤ h ^ (99 / 100 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hh h1.le (show (99 / 100 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have e2 : (2 : ℝ) ^ n * h ≤ 2 * R :=
    (mul_le_mul_of_nonneg_left e1 (by positivity)).trans hn
  have e3 : (2 : ℝ) ^ (n + 1) ≤ 4 * R * h⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hh, pow_succ]
    linarith
  have e4 : ((2 : ℝ) ^ ε) ^ (n + 1) = ((2 : ℝ) ^ (n + 1)) ^ ε := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ε), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_mul zero_le_two,
      mul_comm ε]
  have e5 : ((2 : ℝ) ^ (n + 1)) ^ ε ≤ (4 * R) ^ ε * h ^ (-ε) := by
    refine (Real.rpow_le_rpow (by positivity) e3 hε.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by linarith) (inv_pos.2 hh).le, Real.inv_rpow hh.le, Real.rpow_neg hh.le]
  have e6 := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ (2 : ℝ) ^ ε by linarith) (n + 1)
  rw [e4] at e6
  push_cast at e6
  rw [div_mul_eq_mul_div, le_div_iff₀ hb']
  linarith

/-! ### The steps of the proof -/

/-- Pairs of transversal planes over a fixed line. -/
private lemma pf_two {S : Set (E 1)} (hS : MeasurableSet S) (hS1 : S ⊆ wbox 1) {lam : ℝ}
    (hl : 0 < lam) :
    ENNReal.ofReal lam * volume S ≤
      (∫⁻ p : E 1 × E 1, ind (p.1 ∈ S ∧ p.2 ∈ S ∧ lam / 8 ≤ |p.1 0 - p.2 0|)) +
        ENNReal.ofReal (lam ^ 2) := by
  have hfin : volume S ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [pf_vw1]; exact ENNReal.ofNat_ne_top) (measure_mono hS1)
  refine pf_quad hl hfin ?_
  have mS : Measurable fun q : E 1 ↦ ind (q ∈ S) := measurable_ind hS
  have iS : ∫⁻ q : E 1, ind (q ∈ S) = volume S := by
    have := lintegral_indS volume hS 1
    simpa using this
  have e1 : ∫⁻ p : E 1 × E 1, ind (p.1 ∈ S) * ind (p.2 ∈ S) = volume S * volume S := by
    have := lintegral_prod_mul (μ := (volume : Measure (E 1))) (ν := (volume : Measure (E 1)))
      mS.aemeasurable mS.aemeasurable
    rw [iS] at this
    exact this
  have m1 : Measurable fun p : E 1 × E 1 ↦ p.1 0 := (pf_mE 0).comp measurable_fst
  have m2 : Measurable fun p : E 1 × E 1 ↦ p.2 0 := (pf_mE 0).comp measurable_snd
  have mF : MeasurableSet {p : E 1 × E 1 | p.1 ∈ S ∧ p.2 ∈ S ∧ lam / 8 ≤ |p.1 0 - p.2 0|} :=
    (measurable_fst hS).inter ((measurable_snd hS).inter (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (m1.sub m2))))
  rw [← e1]
  calc ∫⁻ p : E 1 × E 1, ind (p.1 ∈ S) * ind (p.2 ∈ S)
      ≤ ∫⁻ p : E 1 × E 1, (ind (p.1 ∈ S ∧ p.2 ∈ S ∧ lam / 8 ≤ |p.1 0 - p.2 0|) +
          ind (p.1 ∈ S) * ind (|p.2 0 - p.1 0| ≤ lam / 8)) := by
        refine lintegral_mono fun p ↦ ?_
        by_cases h1 : p.1 ∈ S
        swap
        · simp only [ind_false h1, zero_mul]; simp
        by_cases h2 : p.2 ∈ S
        swap
        · simp only [ind_false h2, mul_zero]; simp
        by_cases h3 : lam / 8 ≤ |p.1 0 - p.2 0|
        · simp only [ind_true h1, ind_true h2, ind_true (And.intro h1 (And.intro h2 h3))]
          simp
        · have h4 : |p.2 0 - p.1 0| ≤ lam / 8 := by rw [abs_sub_comm]; exact (not_le.1 h3).le
          simp only [ind_true h1, ind_true h2, ind_true h4]
          simp
    _ = (∫⁻ p : E 1 × E 1, ind (p.1 ∈ S ∧ p.2 ∈ S ∧ lam / 8 ≤ |p.1 0 - p.2 0|)) +
          ∫⁻ p : E 1 × E 1, ind (p.1 ∈ S) * ind (|p.2 0 - p.1 0| ≤ lam / 8) :=
        lintegral_add_left (measurable_ind mF) _
    _ ≤ _ := by
        refine add_le_add le_rfl ((lintegral_prod_le _).trans ?_)
        calc ∫⁻ q : E 1, ∫⁻ q' : E 1, ind (q ∈ S) * ind (|q' 0 - q 0| ≤ lam / 8)
            ≤ ∫⁻ q : E 1, ENNReal.ofReal (lam / 4) * ind (q ∈ S) := by
              refine lintegral_mono fun q ↦ ?_
              rw [lintegral_ind volume (pf_mI (q 0) (lam / 8)), mul_comm]
              refine mul_le_mul' ((pf_vI (q 0) (lam / 8)).trans (le_of_eq ?_)) le_rfl
              congr 1; ring
          _ = ENNReal.ofReal (lam / 4) * volume S := lintegral_indS volume hS _
          _ = volume S * ENNReal.ofReal (lam / 4) := mul_comm _ _

/-- Step 1 at a single point. -/
private lemma pf_mass1 {b a C l c₁ ε η R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)} (H : PlaneScale b a C l c₁ ε η R h X f G)
    {x : Z 3 2} (hx : x ∈ X) {lam : ℝ} (hl : 0 < lam) (hlh : lam / 8 = h ^ η / 8000) :
    ENNReal.ofReal lam * (∫⁻ A, ∫⁻ w, ∫⁻ q, {p : Mat 3 2 × E 2 × E 1 | p ∈ G x}.indicator
      (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, q)) ≤
      (∫⁻ t : Om, Fe f x t.1 * ind (Fl G h η x t)) +
        ENNReal.ofReal (lam ^ 2) * 4 * ∫⁻ A, Fe f x A := by
  have mG := H.good_meas x hx
  have mS : ∀ (A : Mat 3 2) (w : E 2), MeasurableSet {q : E 1 | (A, w, q) ∈ G x} := fun A w ↦
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)) mG
  have mFl : Measurable fun t : Om ↦ Fe f x t.1 * ind (Fl G h η x t) :=
    ((H.meas x).comp measurable_fst).ennreal_ofReal.mul (measurable_ind (pf_mFl mG))
  have k1 : ∀ (A : Mat 3 2) (w : E 2), ENNReal.ofReal lam * (∫⁻ q : E 1,
      {p : Mat 3 2 × E 2 × E 1 | p ∈ G x}.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, q)) ≤
      (∫⁻ p : E 1 × E 1, Fe f x A * ind (Fl G h η x (A, (w, p)))) +
        Fe f x A * ENNReal.ofReal (lam ^ 2) * ind (w ∈ wbox 2) := by
    intro A w
    have e1 : ∫⁻ q : E 1, {p : Mat 3 2 × E 2 × E 1 | p ∈ G x}.indicator
        (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, q) = Fe f x A * volume {q : E 1 | (A, w, q) ∈ G x} := by
      rw [← lintegral_ind volume (mS A w)]
      refine lintegral_congr fun q ↦ ?_
      by_cases hq : (A, w, q) ∈ G x
      · rw [ind_true hq, mul_one]
        exact Set.indicator_of_mem (s := {p : Mat 3 2 × E 2 × E 1 | p ∈ G x}) hq _
      · rw [ind_false hq, mul_zero]
        exact Set.indicator_of_notMem (s := {p : Mat 3 2 × E 2 × E 1 | p ∈ G x}) hq _
    rw [e1, lintegral_const_mul' (Fe f x A) _ ENNReal.ofReal_ne_top, mul_left_comm, mul_assoc,
      ← mul_add]
    refine mul_le_mul' le_rfl ?_
    by_cases hw : w ∈ wbox 2
    · rw [ind_true hw, mul_one]
      have := pf_two (mS A w) (fun q hq ↦ (H.good_dir x hx _ hq).2) hl
      rw [hlh] at this
      exact this
    · have e2 : {q : E 1 | (A, w, q) ∈ G x} = ∅ := by
        ext q
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hq ↦ hw (H.good_dir x hx _ hq).1
      rw [e2, measure_empty, mul_zero]
      simp
  rw [pf_iter mFl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have k2 : ∀ A : Mat 3 2, ENNReal.ofReal lam * (∫⁻ w : E 2, ∫⁻ q : E 1,
      {p : Mat 3 2 × E 2 × E 1 | p ∈ G x}.indicator (fun p ↦ ENNReal.ofReal (f x p.1)) (A, w, q)) ≤
      (∫⁻ w : E 2, ∫⁻ p : E 1 × E 1, Fe f x A * ind (Fl G h η x (A, (w, p)))) +
        ENNReal.ofReal (lam ^ 2) * 4 * Fe f x A := by
    intro A
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono (k1 A)).trans ?_
    rw [lintegral_add_right _
        ((measurable_ind (p := fun w : E 2 ↦ w ∈ wbox 2) (pf_mwbox 2)).const_mul _),
      lintegral_indS volume (pf_mwbox 2), pf_vw2]
    exact add_le_add le_rfl (le_of_eq (by ring))
  refine (lintegral_mono k2).trans (le_of_eq ?_)
  have mFe : Measurable (Fe f x) := (H.meas x).ennreal_ofReal
  rw [lintegral_add_right _ (mFe.const_mul _), lintegral_const_mul _ mFe]

/-- Step 1: two planes through one line. -/
private lemma pf_mass {b a C l c₁ ε η R h : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)}
    (H : PlaneScale b a C l c₁ ε η R h X f G) :
    ENNReal.ofReal (h ^ (2 * η) / 2000) ≤
      ∑ x ∈ X, ∫⁻ t : Om, Fe f x t.1 * ind (Fl G h η x t) := by
  have hp : 0 < h ^ η := Real.rpow_pos_of_pos H.h_pos η
  have hl : 0 < h ^ η / 1000 := by positivity
  have e2 : h ^ (2 * η) = h ^ η * h ^ η := by rw [two_mul, Real.rpow_add H.h_pos]
  have k0 : ∑ x ∈ X, ∫⁻ A, Fe f x A ≤ 64 := by
    refine (pf_sum_int _ X _).trans ?_
    calc ∫⁻ A, ∑ x ∈ X, Fe f x A ≤ ∫⁻ A : Mat 3 2, 1 * ind (A ∈ box 3 2 1) := by
          refine lintegral_mono fun A ↦ ?_
          by_cases hA : A ∈ box 3 2 1
          · rw [ind_true hA, mul_one]; exact pf_one H A
          · rw [ind_false hA, mul_zero]
            exact le_of_eq (Finset.sum_eq_zero fun x _ ↦ pf_Fe_zero H x hA)
      _ = 1 * volume (box 3 2 1) := lintegral_indS volume pf_mbox 1
      _ ≤ 64 := by rw [one_mul]; exact pf_vbox
  have k1 := Finset.sum_le_sum fun x (hx : x ∈ X) ↦
    pf_mass1 H hx hl (show h ^ η / 1000 / 8 = h ^ η / 8000 by ring)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at k1
  have k2 := (mul_le_mul' le_rfl H.good_mass).trans (k1.trans
    (add_le_add le_rfl (mul_le_mul' le_rfl k0)))
  have e3 : ENNReal.ofReal ((h ^ η / 1000) ^ 2) * 4 * 64 =
      ENNReal.ofReal (256 * (h ^ η / 1000) ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc, mul_comm]
    norm_num
  rw [← ENNReal.ofReal_mul hl.le, e3] at k2
  refine pf_cancel k2 (by positivity) ?_
  rw [e2]
  nlinarith [mul_pos hp hp]

private lemma pf_TTs1 (A : Mat 3 2) (w : E 2) (q : E 1) (x y : Z 3 2) :
    (TT A w q (y - x)).1 0 = (TT A w q y).1 0 - (TT A w q x).1 0 := by
  have e : ∀ i, (y - x).1 i = y.1 i - x.1 i := fun _ ↦ rfl
  rw [pf_TT1, pf_TT1, pf_TT1, e, e, e]
  ring

private lemma pf_TTs2 (A : Mat 3 2) (w : E 2) (q : E 1) (x y : Z 3 2) (i : Fin 2) :
    (TT A w q (y - x)).2 i = (TT A w q y).2 i - (TT A w q x).2 i := by
  have e : ∀ i, (y - x).1 i = y.1 i - x.1 i := fun _ ↦ rfl
  have e' : (y - x).2 i = y.2 i - x.2 i := rfl
  rw [pf_TT2, pf_TT2, pf_TT2, e, e, e']
  ring

/-- The three coordinates of a point in the quotient. -/
private noncomputable def TV (t : Om) (x : Z 3 2) : Fin 3 → ℝ :=
  ![(TT t.1 t.2.1 t.2.2.1 x).1 0, (TT t.1 t.2.1 t.2.2.1 x).2 0, (TT t.1 t.2.1 t.2.2.1 x).2 1]

private lemma pf_TV_le {t : Om} {x y : Z 3 2} {r : ℝ}
    (hr : ‖TT t.1 t.2.1 t.2.2.1 (y - x)‖ ≤ r) (i : Fin 3) : |TV t y i - TV t x i| ≤ r := by
  have k1 := (pf_co1 (TT t.1 t.2.1 t.2.2.1 (y - x)) 0).trans hr
  have k2 := fun j ↦ (pf_co2 (TT t.1 t.2.1 t.2.2.1 (y - x)) j).trans hr
  rw [pf_TTs1] at k1
  match i with
  | 0 => exact k1
  | 1 => have := k2 0; rw [pf_TTs2] at this; exact this
  | 2 => have := k2 1; rw [pf_TTs2] at this; exact this

private lemma pf_TV_ge {t : Om} {x y : Z 3 2} {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ i, |TV t y i - TV t x i| ≤ r) : ‖TT t.1 t.2.1 t.2.2.1 (y - x)‖ ≤ 2 * r := by
  refine norm_prod_le_iff.2 ⟨pf_nE (by norm_num) hr fun i ↦ ?_, pf_nE (by norm_num) hr fun i ↦ ?_⟩
  · rw [Subsingleton.elim i 0, pf_TTs1]
    exact hT 0
  · rw [pf_TTs2]
    match i with
    | 0 => exact hT 1
    | 1 => exact hT 2

open Classical in
private lemma ofReal_ind (u : ℝ) (p : Prop) :
    ENNReal.ofReal u * ind p = ENNReal.ofReal (if p then u else 0) := by
  by_cases hp : p
  · rw [ind_true hp, if_pos hp, mul_one]
  · rw [ind_false hp, if_neg hp, mul_zero, ENNReal.ofReal_zero]

/-- Step 2 for fixed parameters, in real numbers. -/
private lemma pf_pairs_re {b a C l c₁ ε η R h : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)}
    (H : PlaneScale b a C l c₁ ε η R h X f G) {m : ℕ} (hm : 2 * R + 1 ≤ m) (T : ℝ) (t : Om)
    [DecidablePred fun x ↦ Fl G h η x t] [∀ x, DecidablePred fun y ↦ Ba G h η x y t] :
    2 * T * ∑ x ∈ X, (if Fl G h η x t then f x t.1 else 0) ≤
      ∑ x ∈ X, ∑ y ∈ X, (if Ba G h η x y t then f x t.1 * f y t.1 else 0) +
        (2 * (m : ℝ) + 1) ^ 3 / h ^ (3.492 - l + ε) * T ^ 2 := by
  classical
  have hh := H.h_pos
  have hμ : 0 < h ^ (3.492 - l + ε) := Real.rpow_pos_of_pos hh _
  set aa : Z 3 2 → ℝ := fun x ↦ if Fl G h η x t then f x t.1 else 0 with haa
  have ha : ∀ x, 0 ≤ aa x := fun x ↦ by
    simp only [haa]
    split_ifs
    · exact H.nonneg x t.1
    · exact le_rfl
  set S : Finset (Z 3 2) := X.filter fun x ↦ Fl G h η x t with hS
  set cc : Z 3 2 → Fin 3 → ℤ := fun x i ↦ ⌊TV t x i / (h / 2)⌋ with hcc
  have k1 := pf_cells X aa ha cc (S.image cc) (fun x hx h0 ↦ by
    refine Finset.mem_image_of_mem cc (Finset.mem_filter.2 ⟨hx, ?_⟩)
    by_contra hF
    exact h0 (if_neg hF)) T
  have k2 : h ^ (3.492 - l + ε) * ((S.image cc).card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 3 := by
    refine pf_count X (fun x ↦ f x t.1) (fun x ↦ H.nonneg x t.1) (H.mass t.1) (TV t) S
      (δ := h / 2) (r := R * h) (by linarith) m ?_
      (fun x y ↦ ‖TT t.1 t.2.1 t.2.2.1 (y - x)‖ ≤ R * h) (fun x y hxy ↦ pf_TV_le hxy) ?_
    · have : R * h / (h / 2) = 2 * R := by field_simp
      rw [this]; exact hm
    · intro x hx
      have hx' := Finset.mem_filter.1 hx
      have g := H.good_tube x hx'.1 _ hx'.2.1
      exact ⟨_, Finset.filter_subset _ _, fun y hy ↦ (Finset.mem_filter.1 hy).2, g⟩
  have k3 : ((S.image cc).card : ℝ) * T ^ 2 ≤
      (2 * (m : ℝ) + 1) ^ 3 / h ^ (3.492 - l + ε) * T ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)
    rw [le_div_iff₀ hμ, mul_comm]
    exact k2
  have k4 : ∑ x ∈ X, ∑ y ∈ X, (if cc x = cc y then aa x * aa y else 0) ≤
      ∑ x ∈ X, ∑ y ∈ X, (if Ba G h η x y t then f x t.1 * f y t.1 else 0) := by
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    have h0 : (0 : ℝ) ≤ if Ba G h η x y t then f x t.1 * f y t.1 else 0 := by
      split_ifs
      · exact mul_nonneg (H.nonneg x _) (H.nonneg y _)
      · exact le_rfl
    by_cases hc : cc x = cc y
    swap
    · rw [if_neg hc]; exact h0
    rw [if_pos hc]
    by_cases hx : Fl G h η x t
    swap
    · have : aa x = 0 := if_neg hx
      rw [this, zero_mul]; exact h0
    by_cases hy : Fl G h η y t
    swap
    · have : aa y = 0 := if_neg hy
      rw [this, mul_zero]; exact h0
    have hT : ‖TT t.1 t.2.1 t.2.2.1 (y - x)‖ ≤ h := by
      refine (pf_TV_ge (r := h / 2) (by linarith) fun i ↦ ?_).trans (by linarith)
      have e := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hc i).symm
      rw [← sub_div, abs_div, abs_of_pos (show 0 < h / 2 by linarith),
        div_lt_one (by linarith)] at e
      exact e.le
    have e1 : aa x = f x t.1 := if_pos hx
    have e2 : aa y = f y t.1 := if_pos hy
    rw [if_pos (show Ba G h η x y t from ⟨hx, hy, hT⟩), e1, e2]
  linarith

/-- Step 2 for fixed parameters. -/
private lemma pf_pairs_pt {b a C l c₁ ε η R h : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)}
    (H : PlaneScale b a C l c₁ ε η R h X f G) {m : ℕ} (hm : 2 * R + 1 ≤ m) {T : ℝ} (hT : 0 ≤ T)
    (t : Om) :
    ENNReal.ofReal (2 * T) * ∑ x ∈ X, Fe f x t.1 * ind (Fl G h η x t) ≤
      (∑ x ∈ X, ∑ y ∈ X, Fe f x t.1 * Fe f y t.1 * ind (Ba G h η x y t)) +
        ENNReal.ofReal ((2 * (m : ℝ) + 1) ^ 3 / h ^ (3.492 - l + ε) * T ^ 2) * ind (t ∈ La) := by
  classical
  by_cases ht : t ∈ La
  swap
  · have : ∑ x ∈ X, Fe f x t.1 * ind (Fl G h η x t) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ pf_out H hx ht id
    rw [this, mul_zero]
    simp
  have hμ : 0 < h ^ (3.492 - l + ε) := Real.rpow_pos_of_pos H.h_pos _
  have e1 : ∑ x ∈ X, Fe f x t.1 * ind (Fl G h η x t) =
      ENNReal.ofReal (∑ x ∈ X, (if Fl G h η x t then f x t.1 else 0)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by
      split_ifs
      · exact H.nonneg x t.1
      · exact le_rfl]
    exact Finset.sum_congr rfl fun x _ ↦ ofReal_ind _ _
  have n2 : ∀ x y : Z 3 2, (0 : ℝ) ≤ if Ba G h η x y t then f x t.1 * f y t.1 else 0 := fun x y ↦ by
    split_ifs
    · exact mul_nonneg (H.nonneg x _) (H.nonneg y _)
    · exact le_rfl
  have e2 : ∑ x ∈ X, ∑ y ∈ X, Fe f x t.1 * Fe f y t.1 * ind (Ba G h η x y t) =
      ENNReal.ofReal (∑ x ∈ X, ∑ y ∈ X, (if Ba G h η x y t then f x t.1 * f y t.1 else 0)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ n2 x y]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ n2 x y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← ofReal_ind, ENNReal.ofReal_mul (H.nonneg x t.1)]
    rfl
  rw [e1, e2, ind_true ht, mul_one, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ n2 x y)
      (by positivity)]
  exact ENNReal.ofReal_le_ofReal (pf_pairs_re H hm T t)

/-- Step 2: pairs of points in the same cell of the quotient. Uses `pf_mass`, `pf_cells`,
`pf_count`. -/
private lemma pf_pairs {R : ℝ} (hR : 10 ≤ R) : ∃ c : ℝ, 0 < c ∧
    ∀ (b a C l c₁ ε η h : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
      (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)),
      PlaneScale b a C l c₁ ε η R h X f G →
      ENNReal.ofReal (c * h ^ (3.492 - l + ε + 4 * η)) ≤ PI X f (Ba G h η) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * R + 1)
  set N : ℝ := (2 * (m : ℝ) + 1) ^ 3 with hN
  have hN0 : 0 < N := by positivity
  refine ⟨1 / (4000000 * 1024 * N), by positivity, fun b a C l c₁ ε η h X f G H ↦ ?_⟩
  have hh := H.h_pos
  set μ : ℝ := h ^ (3.492 - l + ε) with hμd
  have hμ : 0 < μ := Real.rpow_pos_of_pos hh _
  set P : ℝ := h ^ (2 * η) with hPd
  have hP : 0 < P := Real.rpow_pos_of_pos hh _
  have e0 : h ^ (3.492 - l + ε + 4 * η) = μ * P * P := by
    rw [hμd, hPd, ← Real.rpow_add hh, ← Real.rpow_add hh]
    congr 1; ring
  set T : ℝ := P * μ / (2000 * 1024 * N) with hTd
  have hT : 0 < T := by positivity
  have mB : ∀ x ∈ X, ∀ y ∈ X, Measurable fun t : Om ↦
      Fe f x t.1 * Fe f y t.1 * ind (Ba G h η x y t) := fun x hx y hy ↦
    pf_mterm H.meas (pf_mBa (H.good_meas x hx) (H.good_meas y hy))
  have k1 : ENNReal.ofReal (2 * T) * ∑ x ∈ X, ∫⁻ t : Om, Fe f x t.1 * ind (Fl G h η x t) ≤
      PI X f (Ba G h η) + ENNReal.ofReal (N / μ * T ^ 2) * 1024 := by
    calc ENNReal.ofReal (2 * T) * ∑ x ∈ X, ∫⁻ t : Om, Fe f x t.1 * ind (Fl G h η x t)
        ≤ ENNReal.ofReal (2 * T) * ∫⁻ t : Om, ∑ x ∈ X, Fe f x t.1 * ind (Fl G h η x t) :=
          mul_le_mul' le_rfl (pf_sum_int _ X _)
      _ = ∫⁻ t : Om, ENNReal.ofReal (2 * T) * ∑ x ∈ X, Fe f x t.1 * ind (Fl G h η x t) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ t : Om, ((∑ x ∈ X, ∑ y ∈ X, Fe f x t.1 * Fe f y t.1 * ind (Ba G h η x y t)) +
            ENNReal.ofReal (N / μ * T ^ 2) * ind (t ∈ La)) :=
          lintegral_mono fun t ↦ pf_pairs_pt H hm hT.le t
      _ = (∫⁻ t : Om, ∑ x ∈ X, ∑ y ∈ X, Fe f x t.1 * Fe f y t.1 * ind (Ba G h η x y t)) +
            ∫⁻ t : Om, ENNReal.ofReal (N / μ * T ^ 2) * ind (t ∈ La) :=
          lintegral_add_left (Finset.measurable_fun_sum _ fun x hx ↦
            Finset.measurable_fun_sum _ fun y hy ↦ mB x hx y hy) _
      _ ≤ _ := by
          refine add_le_add (le_of_eq ?_) ?_
          · unfold PI
            rw [lintegral_finsetSum X fun x hx ↦ Finset.measurable_fun_sum _ fun y hy ↦ mB x hx y hy]
            exact Finset.sum_congr rfl fun x hx ↦ lintegral_finsetSum X fun y hy ↦ mB x hx y hy
          · rw [lintegral_indS volume pf_mLa]
            exact mul_le_mul' le_rfl pf_vLa
  have k2 := (mul_le_mul' le_rfl (pf_mass H)).trans k1
  have e3 : ENNReal.ofReal (N / μ * T ^ 2) * 1024 = ENNReal.ofReal (N / μ * T ^ 2 * 1024) := by
    rw [ENNReal.ofReal_mul (show 0 ≤ N / μ * T ^ 2 by positivity), ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_mul (by positivity), e3] at k2
  refine pf_cancel k2 (by positivity) (le_of_eq ?_)
  rw [e0, hTd]
  field_simp
  ring

/-- Step 3: near pairs. -/
private lemma pf_near : ∃ c : ℝ, 0 < c ∧
    ∀ (b a C l c₁ ε η R h r : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
      (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)), h ≤ r → r ≤ 1 →
      PlaneScale b a C l c₁ ε η R h X f G →
      PI X f (fun x y t ↦ Ba G h η x y t ∧ ‖y - x‖ ≤ r) ≤
        ENNReal.ofReal (c * (h ^ (-ε) * r ^ (3.492 : ℝ))) := by
  refine ⟨1024, by norm_num, fun b a C l c₁ ε η R h r X f G hr hr1 H ↦ ?_⟩
  have k := pf_PI_box H (Φ := fun x y t ↦ Ba G h η x y t ∧ ‖y - x‖ ≤ r) (fun x y t ht ↦ ht.1.1)
    (M := ENNReal.ofReal (h ^ (-ε) * r ^ (3.492 : ℝ))) (fun t x hx ↦
      pf_inner H.nonneg (H.ball_le x hx t.1 r hr hr1) fun y _ hy ↦ by
        rw [norm_sub_rev]; exact hy.2)
  refine k.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1024), ENNReal.ofReal_ofNat, mul_comm]

/-- A translation of the direction inside the first plane. -/
private noncomputable def sh (α : ℝ) (t : Om) : Om :=
  (t.1, t.2.1 + α • (WithLp.toLp 2 ![1, t.2.2.1 0] : E 2), t.2.2)

private lemma sh0 (α : ℝ) (t : Om) : (sh α t).2.1 0 = t.2.1 0 + α := by simp [sh]

private lemma sh1 (α : ℝ) (t : Om) : (sh α t).2.1 1 = t.2.1 1 + α * t.2.2.1 0 := by simp [sh]

private lemma pf_msh : Measurable fun p : ℝ × Om ↦ sh p.1 p.2 := by
  have m0 : Measurable fun p : ℝ × Om ↦ p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have m1 : Measurable fun p : ℝ × Om ↦ p.2.2.2.1 0 :=
    (pf_mE 0).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have m2 : Measurable fun p : ℝ × Om ↦ (![1, p.2.2.2.1 0] : Fin 2 → ℝ) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    match i with
    | 0 => exact measurable_const
    | 1 => exact m1
  have m3 : Measurable fun p : ℝ × Om ↦ (WithLp.toLp 2 ![1, p.2.2.2.1 0] : E 2) :=
    (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp m2
  have m4 : Measurable fun p : ℝ × Om ↦ p.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have m5 : Measurable fun p : ℝ × Om ↦ p.2.1 := measurable_fst.comp measurable_snd
  exact m5.prodMk ((m0.add (measurable_fst.smul m3)).prodMk m4)

private lemma pf_TT_sh (α : ℝ) (t : Om) (z : Z 3 2) :
    TT (sh α t).1 (sh α t).2.1 (sh α t).2.2.1 z = TT t.1 t.2.1 t.2.2.1 z := by
  have e1 : (sh α t).1 = t.1 := rfl
  have e2 : (sh α t).2.2.1 = t.2.2.1 := rfl
  rw [e1, e2]
  refine Prod.ext ?_ ?_
  · ext i
    rw [Subsingleton.elim i 0, pf_TT1, pf_TT1, sh0, sh1]
    ring
  · ext i
    rw [pf_TT2, pf_TT2, pf_sl1, pf_sl1, pf_sl2, sh0, sh1]
    ring

private lemma pf_shear {F : Om → ℝ≥0∞} (hF : Measurable F) (α : ℝ) :
    ∫⁻ t, F (sh α t) = ∫⁻ t, F t := by
  have hs : Measurable fun t : Om ↦ F (sh α t) := hF.comp (pf_msh.comp measurable_prodMk_left)
  have e : ∀ {F : Om → ℝ≥0∞}, Measurable F →
      ∫⁻ t, F t = ∫⁻ A : Mat 3 2, ∫⁻ p : E 1 × E 1, ∫⁻ w : E 2, F (A, (w, p)) := by
    intro F hF
    refine (lintegral_prod F hF.aemeasurable).trans (lintegral_congr fun A ↦ ?_)
    exact lintegral_prod_symm (fun u : E 2 × E 1 × E 1 ↦ F (A, u))
      (hF.comp measurable_prodMk_left).aemeasurable
  rw [e hs, e hF]
  refine lintegral_congr fun A ↦ lintegral_congr fun p ↦ ?_
  exact lintegral_add_right_eq_self (μ := (volume : Measure (E 2))) (fun w : E 2 ↦ F (A, (w, p)))
    (α • (WithLp.toLp 2 ![1, p.1 0] : E 2))

private lemma pf_abs3 {u v w : ℝ} : |u + (v + w)| ≤ |u| + (|v| + |w|) :=
  (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))

private lemma pf_mul1 {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hu (abs_nonneg _) hv

private lemma pf_sl1_le {A : Mat 3 2} (hA : A ∈ box 3 2 1) {w : E 2} (hw : w ∈ wbox 2) (i : Fin 2) :
    |slope A w i| ≤ 3 := by
  rw [pf_sl1]
  have := pf_mul1 (hA i 1) (hw 0)
  have := pf_mul1 (hA i 2) (hw 1)
  have := hA i 0
  exact pf_abs3.trans (by linarith)

private lemma pf_sl2_le {A : Mat 3 2} (hA : A ∈ box 3 2 1) {q : E 1} (hq : q ∈ wbox 1) (i : Fin 2) :
    |slope (tailC A) q i| ≤ 2 := by
  rw [pf_sl2]
  have := pf_mul1 (hA i 2) (hq 0)
  have := hA i 1
  exact (abs_add_le _ _).trans (by linarith)

/-- For a point close to the plane, the directions in the plane that see it almost along the line
form a short interval. -/
private lemma pf_alpha {t : Om} (hA : t.1 ∈ box 3 2 1) (hq : t.2.2.1 ∈ wbox 1) {z : Z 3 2} {h τ : ℝ}
    (hT : ‖TT t.1 t.2.1 t.2.2.1 z‖ ≤ h) (hh : 0 < h) (hD : 16 * h ≤ ‖z‖) (hτ : τ ≤ 1 / 16) :
    ∃ m : ℝ, ∀ α : ℝ, (sh α t).2.1 ∈ wbox 2 → De z (sh α t) < τ * ‖z‖ →
      α ∈ Icc (m - 10 * τ) (m + 10 * τ) := by
  by_cases hex : ∃ α : ℝ, (sh α t).2.1 ∈ wbox 2 ∧ De z (sh α t) < τ * ‖z‖
  swap
  · exact ⟨0, fun α h1 h2 ↦ (hex ⟨α, h1, h2⟩).elim⟩
  obtain ⟨β, hβ1, hβ2⟩ := hex
  have hz : 0 < ‖z‖ := by linarith
  rw [← pf_TT_sh β t z] at hT
  have k1 := (pf_co1 _ 0).trans hT
  have k2 := fun j ↦ (pf_co2 _ j).trans hT
  rw [pf_TT1] at k1
  have k20 := k2 0
  have k21 := k2 1
  rw [pf_TT2] at k20 k21
  have g : ‖z‖ ≤ 10 * |z.1 0| := by
    refine pf_geo (hβ1 0) (hβ1 1) (hq 0) (pf_sl1_le hA hβ1 0) (pf_sl2_le hA hq 0)
      (pf_sl1_le hA hβ1 1) (pf_sl2_le hA hq 1) k1 k20 k21 hβ2.le hτ hD hz ?_
    intro s hs s0 s1 s2 s3 s4
    refine norm_prod_le_iff.2 ⟨pf_nE (by norm_num) hs fun i ↦ ?_, pf_nE (by norm_num) hs fun i ↦ ?_⟩
    · match i with
      | 0 => exact s0
      | 1 => exact s1
      | 2 => exact s2
    · match i with
      | 0 => exact s3
      | 1 => exact s4
  have hz0 : 0 < |z.1 0| := by linarith
  have hz1 : z.1 0 ≠ 0 := abs_pos.1 hz0
  have hτ0 : 0 < τ := by
    have : 0 < τ * ‖z‖ := lt_of_le_of_lt (abs_nonneg _) hβ2
    exact (mul_pos_iff_of_pos_right hz).1 this
  refine ⟨z.1 1 / z.1 0 - t.2.1 0, fun α _ h2 ↦ ?_⟩
  have e : z.1 1 - z.1 0 * (sh α t).2.1 0 = -(z.1 0 * (α - (z.1 1 / z.1 0 - t.2.1 0))) := by
    rw [sh0]; field_simp; ring
  have h3 : |z.1 0| * |α - (z.1 1 / z.1 0 - t.2.1 0)| < τ * ‖z‖ := by
    have h4 : |z.1 1 - z.1 0 * (sh α t).2.1 0| < τ * ‖z‖ := h2
    rwa [e, abs_neg, abs_mul] at h4
  have h5 : |z.1 0| * |α - (z.1 1 / z.1 0 - t.2.1 0)| < |z.1 0| * (10 * τ) := by nlinarith
  have h6 := abs_le.1 (lt_of_mul_lt_mul_left h5 hz0.le).le
  exact ⟨by linarith [h6.1], by linarith [h6.2]⟩

/-- The parameters in a larger chart. -/
private def Lb : Set Om := box 3 2 1 ×ˢ ({w : E 2 | ∀ i, w i ∈ Icc (-2 : ℝ) 2} ×ˢ (wbox 1 ×ˢ wbox 1))

private lemma pf_mLb : MeasurableSet Lb := by
  have h : {w : E 2 | ∀ i, w i ∈ Icc (-2 : ℝ) 2} = ⋂ i : Fin 2, {w : E 2 | w i ∈ Icc (-2 : ℝ) 2} := by
    ext w; simp
  refine pf_mbox.prod (MeasurableSet.prod ?_ ((pf_mwbox 1).prod (pf_mwbox 1)))
  rw [h]
  exact MeasurableSet.iInter fun i ↦ (pf_mE i) measurableSet_Icc

private lemma pf_vLb : (volume : Measure Om) Lb ≤ 4096 := by
  unfold Lb
  rw [pf_prod4, pf_vE, pf_vw1, show (2 - -2 : ℝ) = 4 by norm_num, ENNReal.ofReal_ofNat]
  calc volume (box 3 2 1) * (4 ^ 2 * (2 * 2)) ≤ (64 : ℝ≥0∞) * (4 ^ 2 * (2 * 2)) :=
        mul_le_mul' pf_vbox le_rfl
    _ = 4096 := by norm_num

/-- The pairs of step 4. -/
private def Li (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)) (h η τ : ℝ) (x y : Z 3 2) (t : Om) : Prop :=
  Ba G h η x y t ∧ 16 * h ≤ ‖y - x‖ ∧ De (y - x) t < τ * ‖y - x‖

/-- Step 4 for a fixed point, after integration in the direction of the plane. -/
private lemma pf_line_x {b a C l c₁ ε η R h τ : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)} (hR : 10 ≤ R)
    (hτ : τ ≤ 1 / 16) (H : PlaneScale b a C l c₁ ε η R h X f G) {t : Om} (hA : t.1 ∈ box 3 2 1)
    {x : Z 3 2} (hx : x ∈ X) :
    ∑ y ∈ X, Fe f y t.1 * ∫⁻ α : ℝ, ind (Li G h η τ x y (sh α t)) ≤
      ENNReal.ofReal (20 * τ) * ENNReal.ofReal (h ^ (3.492 - l - ε)) := by
  have hh := H.h_pos
  by_cases hex : ∃ α : ℝ, Fl G h η x (sh α t)
  swap
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun y _ ↦ ?_)) (by simp : (0 : ℝ≥0∞) ≤ _)
    have : ∀ α : ℝ, ind (Li G h η τ x y (sh α t)) = 0 := fun α ↦
      ind_false fun hL ↦ hex ⟨α, hL.1.1⟩
    simp [this]
  obtain ⟨β, hβ⟩ := hex
  have hq : t.2.2.1 ∈ wbox 1 := (pf_Fl_dir H hx hβ).2.1
  have k1 : ∀ y ∈ X, ∫⁻ α : ℝ, ind (Li G h η τ x y (sh α t)) ≤
      ENNReal.ofReal (20 * τ) * ind (‖TT t.1 t.2.1 t.2.2.1 (y - x)‖ ≤ h) := by
    intro y _
    by_cases hT : ‖TT t.1 t.2.1 t.2.2.1 (y - x)‖ ≤ h ∧ 16 * h ≤ ‖y - x‖
    swap
    · have : ∀ α : ℝ, ind (Li G h η τ x y (sh α t)) = 0 := fun α ↦
        ind_false fun hL ↦ hT ⟨by rw [← pf_TT_sh α]; exact hL.1.2.2, hL.2.1⟩
      simp [this]
    obtain ⟨m, hm⟩ := pf_alpha hA hq hT.1 hh hT.2 hτ
    rw [ind_true hT.1, mul_one]
    calc ∫⁻ α : ℝ, ind (Li G h η τ x y (sh α t))
        ≤ ∫⁻ α : ℝ, 1 * ind (α ∈ Icc (m - 10 * τ) (m + 10 * τ)) := by
          refine lintegral_mono fun α ↦ ?_
          rw [one_mul]
          exact ind_mono fun hL ↦ hm α (pf_Fl_dir H hx hL.1.1).1 hL.2.2
      _ = 1 * volume (Icc (m - 10 * τ) (m + 10 * τ)) := lintegral_indS volume measurableSet_Icc 1
      _ = ENNReal.ofReal (20 * τ) := by
          rw [one_mul, Real.volume_Icc]
          congr 1; ring
  have g := H.good_tube_le x hx _ hβ.1
  calc ∑ y ∈ X, Fe f y t.1 * ∫⁻ α : ℝ, ind (Li G h η τ x y (sh α t))
      ≤ ∑ y ∈ X, Fe f y t.1 *
          (ENNReal.ofReal (20 * τ) * ind (‖TT t.1 t.2.1 t.2.2.1 (y - x)‖ ≤ h)) :=
        Finset.sum_le_sum fun y hy ↦ mul_le_mul' le_rfl (k1 y hy)
    _ = ENNReal.ofReal (20 * τ) *
          ∑ y ∈ X, Fe f y t.1 * ind (‖TT t.1 t.2.1 t.2.2.1 (y - x)‖ ≤ h) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ mul_left_comm _ _ _
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (pf_inner (A := t.1) H.nonneg g fun y _ hy ↦ ?_)
        have e : TT (sh β t).1 (sh β t).2.1 (sh β t).2.2.1 (y - x) =
          TT t.1 t.2.1 t.2.2.1 (y - x) := pf_TT_sh β t (y - x)
        have k : ‖TT (sh β t).1 (sh β t).2.1 (sh β t).2.2.1 (y - x)‖ ≤ R * h := by
          rw [e]; exact hy.trans (by nlinarith)
        exact k

private lemma pf_mLi {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)} {h η τ : ℝ} {x y : Z 3 2}
    (hx : MeasurableSet (G x)) (hy : MeasurableSet (G y)) :
    MeasurableSet {t : Om | Li G h η τ x y t} :=
  (pf_mBa hx hy).inter ((MeasurableSet.const (16 * h ≤ ‖y - x‖)).inter
    (measurableSet_lt (pf_mDe (y - x)) measurable_const))

/-- Step 4 for fixed parameters, averaged over a translation in the plane. -/
private lemma pf_line_pt {b a C l c₁ ε η R h τ : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)} (hR : 10 ≤ R)
    (hτ : τ ≤ 1 / 16) (H : PlaneScale b a C l c₁ ε η R h X f G) (t : Om) :
    ∫⁻ α : ℝ in Icc 0 1, ∑ x ∈ X, ∑ y ∈ X,
      Fe f x t.1 * Fe f y t.1 * ind (Li G h η τ x y (sh α t)) ≤
      ENNReal.ofReal (20 * τ) * ENNReal.ofReal (h ^ (3.492 - l - ε)) * ind (t ∈ Lb) := by
  by_cases hA : t.1 ∈ box 3 2 1
  swap
  · have : ∀ α : ℝ, ∑ x ∈ X, ∑ y ∈ X,
        Fe f x t.1 * Fe f y t.1 * ind (Li G h η τ x y (sh α t)) = 0 := fun α ↦
      Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
        rw [pf_Fe_zero H x hA, zero_mul, zero_mul]
    simp [this]
  by_cases ht : t ∈ Lb
  swap
  · refine le_trans (le_of_eq ?_) (by simp : (0 : ℝ≥0∞) ≤ _)
    refine (setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Icc fun α hα ↦ ?_).trans (by simp)
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rw [ind_false, mul_zero]
    intro hL
    have d := pf_Fl_dir H hx hL.1.1
    refine ht ⟨hA, fun i ↦ ?_, d.2.1, d.2.2⟩
    have d0 := abs_le.1 (d.1 0)
    have d1 := abs_le.1 (d.1 1)
    rw [sh0] at d0
    rw [sh1] at d1
    have d2 := abs_le.1 (show |t.2.2.1 0| ≤ 1 from d.2.1 0)
    match i with
    | 0 => exact ⟨by linarith [hα.1, hα.2], by linarith [hα.1, hα.2]⟩
    | 1 => exact ⟨by nlinarith [hα.1, hα.2], by nlinarith [hα.1, hα.2]⟩
  rw [ind_true ht, mul_one]
  have mI : ∀ x ∈ X, ∀ y ∈ X, Measurable fun α : ℝ ↦ ind (Li G h η τ x y (sh α t)) :=
    fun x hx y hy ↦ (measurable_ind (pf_mLi (H.good_meas x hx) (H.good_meas y hy))).comp
      (pf_msh.comp (measurable_id.prodMk measurable_const))
  have mI' : ∀ x ∈ X, ∀ y ∈ X, Measurable fun α : ℝ ↦
      Fe f x t.1 * Fe f y t.1 * ind (Li G h η τ x y (sh α t)) :=
    fun x hx y hy ↦ (mI x hx y hy).const_mul _
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_finsetSum X fun x hx ↦ Finset.measurable_fun_sum _ fun y hy ↦ mI' x hx y hy]
  calc ∑ x ∈ X, ∫⁻ α : ℝ, ∑ y ∈ X, Fe f x t.1 * Fe f y t.1 * ind (Li G h η τ x y (sh α t))
      = ∑ x ∈ X, Fe f x t.1 *
          ∑ y ∈ X, Fe f y t.1 * ∫⁻ α : ℝ, ind (Li G h η τ x y (sh α t)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [lintegral_finsetSum X fun y hy ↦ mI' x hx y hy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [lintegral_const_mul _ (mI x hx y hy), mul_assoc]
    _ ≤ ∑ x ∈ X, Fe f x t.1 *
          (ENNReal.ofReal (20 * τ) * ENNReal.ofReal (h ^ (3.492 - l - ε))) :=
        Finset.sum_le_sum fun x hx ↦ mul_le_mul' le_rfl (pf_line_x hR hτ H hA hx)
    _ = (∑ x ∈ X, Fe f x t.1) *
          (ENNReal.ofReal (20 * τ) * ENNReal.ofReal (h ^ (3.492 - l - ε))) := by
        rw [Finset.sum_mul]
    _ ≤ 1 * (ENNReal.ofReal (20 * τ) * ENNReal.ofReal (h ^ (3.492 - l - ε))) :=
        mul_le_mul' (pf_one H t.1) le_rfl
    _ = _ := one_mul _

/-- Step 4: pairs almost in the direction of the common line. Uses `pf_geo` and a translation of
`w` along `(1, q)`, which does not change `TT`. -/
private lemma pf_line : ∃ c : ℝ, 0 < c ∧
    ∀ (b a C l c₁ ε η R h τ : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
      (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)), 10 ≤ R → 0 < τ → τ ≤ 1 / 16 →
      PlaneScale b a C l c₁ ε η R h X f G →
      PI X f (fun x y t ↦ Ba G h η x y t ∧ 16 * h ≤ ‖y - x‖ ∧ De (y - x) t < τ * ‖y - x‖) ≤
        ENNReal.ofReal (c * (τ * h ^ (3.492 - l - ε))) := by
  refine ⟨81920, by norm_num, fun b a C l c₁ ε η R h τ X f G hR hτ0 hτ H ↦ ?_⟩
  set F : Om → ℝ≥0∞ := fun t ↦
    ∑ x ∈ X, ∑ y ∈ X, Fe f x t.1 * Fe f y t.1 * ind (Li G h η τ x y t) with hF
  have mF : Measurable F := Finset.measurable_fun_sum _ fun x hx ↦
    Finset.measurable_fun_sum _ fun y hy ↦
      pf_mterm H.meas (pf_mLi (H.good_meas x hx) (H.good_meas y hy))
  have mF2 : Measurable (Function.uncurry fun (α : ℝ) (t : Om) ↦ F (sh α t)) := mF.comp pf_msh
  have hP : 0 ≤ h ^ (3.492 - l - ε) := Real.rpow_nonneg H.h_pos.le _
  calc PI X f (Li G h η τ) ≤ ∫⁻ t, F t := pf_PI_int X f _
    _ = ∫⁻ _α : ℝ in Icc 0 1, ∫⁻ t, F t := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    _ = ∫⁻ α : ℝ in Icc 0 1, ∫⁻ t, F (sh α t) := lintegral_congr fun α ↦ (pf_shear mF α).symm
    _ = ∫⁻ t, ∫⁻ α : ℝ in Icc 0 1, F (sh α t) := lintegral_lintegral_swap mF2.aemeasurable
    _ ≤ ∫⁻ t, ENNReal.ofReal (20 * τ) * ENNReal.ofReal (h ^ (3.492 - l - ε)) * ind (t ∈ Lb) :=
        lintegral_mono fun t ↦ pf_line_pt hR hτ H t
    _ = ENNReal.ofReal (20 * τ) * ENNReal.ofReal (h ^ (3.492 - l - ε)) * volume Lb :=
        lintegral_indS volume pf_mLb _
    _ ≤ ENNReal.ofReal (20 * τ) * ENNReal.ofReal (h ^ (3.492 - l - ε)) * 4096 :=
        mul_le_mul' le_rfl pf_vLb
    _ = ENNReal.ofReal (81920 * (τ * h ^ (3.492 - l - ε))) := by
        rw [show 81920 * (τ * h ^ (3.492 - l - ε)) = 20 * τ * h ^ (3.492 - l - ε) * 4096 by ring,
          ENNReal.ofReal_mul (show 0 ≤ 20 * τ * h ^ (3.492 - l - ε) by positivity),
          ENNReal.ofReal_mul (show 0 ≤ 20 * τ by positivity), ENNReal.ofReal_ofNat]

/-- The planes over a fixed line that contain a given point up to `h`. -/
private lemma pf_vJ (a b : ℝ) {h δ : ℝ} (hδ : 0 < δ) (hh : 0 ≤ h) :
    (volume : Measure (E 1)) {q | |a - b * q 0| ≤ h ∧ δ ≤ |b|} ≤ ENNReal.ofReal (2 * h / δ) := by
  by_cases hb : δ ≤ |b|
  · have hb0 : 0 < |b| := lt_of_lt_of_le hδ hb
    have hb1 : b ≠ 0 := abs_pos.1 hb0
    refine (measure_mono (t := {q : E 1 | |q 0 - a / b| ≤ h / |b|}) fun q hq ↦ ?_).trans
      ((pf_vI (a / b) (h / |b|)).trans (ENNReal.ofReal_le_ofReal ?_))
    · have e : a - b * q 0 = -(b * (q 0 - a / b)) := by field_simp; ring
      have h1 : |a - b * q 0| ≤ h := hq.1
      rw [e, abs_neg, abs_mul] at h1
      show |q 0 - a / b| ≤ h / |b|
      rw [le_div_iff₀ hb0, mul_comm]
      exact h1
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by linarith) hδ hb
  · have e : {q : E 1 | |a - b * q 0| ≤ h ∧ δ ≤ |b|} = ∅ := by
      ext q; simp [hb]
    rw [e, measure_empty]
    simp

private lemma pf_mJ (a b h δ : ℝ) : MeasurableSet {q : E 1 | |a - b * q 0| ≤ h ∧ δ ≤ |b|} := by
  have m0 : Measurable fun q : E 1 ↦ q 0 := pf_mE 0
  have m1 : Measurable fun q : E 1 ↦ a - b * q 0 := (m0.const_mul b).const_sub a
  exact (measurableSet_le (continuous_abs.measurable.comp m1) measurable_const).inter
    (MeasurableSet.const _)

/-- The integral over the direction and the two planes. -/
private lemma pf_gu {J : E 2 → Set (E 1)} {K : ℝ≥0∞} (hJm : ∀ w, MeasurableSet (J w))
    (hJ : ∀ w, volume (J w) ≤ K) :
    ∫⁻ u : E 2 × E 1 × E 1, ind (u.1 ∈ wbox 2) * (ind (u.2.1 ∈ J u.1) * ind (u.2.2 ∈ wbox 1)) ≤
      4 * (K * 2) := by
  have k1 : ∀ w : E 2, ∫⁻ p : E 1 × E 1, ind (p.1 ∈ J w) * ind (p.2 ∈ wbox 1) ≤ K * 2 := by
    intro w
    refine (lintegral_prod_le _).trans ?_
    have e : ∀ q : E 1, ∫⁻ q' : E 1, ind (q ∈ J w) * ind (q' ∈ wbox 1) = ind (q ∈ J w) * 2 := by
      intro q
      rw [lintegral_indS volume (pf_mwbox 1), pf_vw1]
    calc ∫⁻ q : E 1, ∫⁻ q' : E 1, ind (q ∈ J w) * ind (q' ∈ wbox 1)
        = ∫⁻ q : E 1, 2 * ind (q ∈ J w) := lintegral_congr fun q ↦ by rw [e q, mul_comm]
      _ = 2 * volume (J w) := lintegral_indS volume (hJm w) 2
      _ ≤ K * 2 := by rw [mul_comm]; exact mul_le_mul' (hJ w) le_rfl
  refine (lintegral_prod_le _).trans ?_
  calc ∫⁻ w : E 2, ∫⁻ p : E 1 × E 1, ind (w ∈ wbox 2) * (ind (p.1 ∈ J w) * ind (p.2 ∈ wbox 1))
      ≤ ∫⁻ w : E 2, (K * 2) * ind (w ∈ wbox 2) := by
        refine lintegral_mono fun w ↦ ?_
        rw [lintegral_const_mul' _ _ (ind_ne_top _), mul_comm (K * 2)]
        exact mul_le_mul' le_rfl (k1 w)
    _ = (K * 2) * volume (wbox 2) := lintegral_indS volume (pf_mwbox 2) _
    _ = 4 * (K * 2) := by rw [pf_vw2, mul_comm]

/-- Step 6: integration over `q` and the base bound. -/
private lemma pf_base : ∃ c : ℝ, 0 < c ∧
    ∀ (b a C l c₁ ε η R h ρ τ : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
      (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)), 10 ≤ R → 0 < τ → 0 < ρ →
      PlaneScale b a C l c₁ ε η R h X f G →
      PI X f (Ps G h η ρ τ) ≤ ENNReal.ofReal (c * (h / (τ * ρ) * h ^ (b - ε))) := by
  refine ⟨1024, by norm_num, fun b a C l c₁ ε η R h ρ τ X f G hR hτ hρ H ↦ ?_⟩
  have hh := H.h_pos
  have hδ : 0 < τ * ρ := mul_pos hτ hρ
  set K : ℝ≥0∞ := ENNReal.ofReal (2 * h / (τ * ρ)) with hK
  set Q : Z 3 2 → Z 3 2 → Mat 3 2 → Prop := fun x y A ↦ ‖PA A (y - x)‖ ≤ R * h ∧ A ∈ box 3 2 1
    with hQ
  have s1 : ∀ x ∈ X, ∀ y ∈ X, ∫⁻ t : Om, Fe f x t.1 * Fe f y t.1 * ind (Ps G h η ρ τ x y t) ≤
      ∫⁻ A : Mat 3 2, Fe f x A * Fe f y A * ind (Q x y A) * (4 * (K * 2)) := by
    intro x hx y hy
    set z := y - x with hz
    set J : E 2 → Set (E 1) := fun w ↦
      {q | |z.1 2 - z.1 0 * w 1 - (z.1 1 - z.1 0 * w 0) * q 0| ≤ h ∧
        τ * ρ ≤ |z.1 1 - z.1 0 * w 0|} with hJ
    refine (lintegral_prod_le _).trans (lintegral_mono fun A ↦ ?_)
    have hfin : Fe f x A * Fe f y A * ind (Q x y A) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ind_ne_top _)
    have pt : ∀ u : E 2 × E 1 × E 1, Fe f x A * Fe f y A * ind (Ps G h η ρ τ x y (A, u)) ≤
        Fe f x A * Fe f y A * ind (Q x y A) *
          (ind (u.1 ∈ wbox 2) * (ind (u.2.1 ∈ J u.1) * ind (u.2.2 ∈ wbox 1))) := by
      intro u
      by_cases hA : A ∈ box 3 2 1
      swap
      · rw [pf_Fe_zero H x hA]; simp
      by_cases hP : Ps G h η ρ τ x y (A, u)
      swap
      · rw [ind_false hP]; simp
      have d := pf_Fl_dir H hx hP.1.1
      have hT : ‖TT A u.1 u.2.1 z‖ ≤ h := hP.1.2.2
      have q1 : Q x y A := ⟨(pf_PA hA hT).trans (by nlinarith), hA⟩
      have q2 : u.2.1 ∈ J u.1 := by
        refine ⟨?_, hP.2.2.2⟩
        rw [← pf_TT1 A u.1 u.2.1 z]
        exact (pf_co1 _ 0).trans hT
      rw [ind_true hP, ind_true q1, ind_true d.1, ind_true q2, ind_true d.2.2]
      simp
    calc ∫⁻ u : E 2 × E 1 × E 1, Fe f x A * Fe f y A * ind (Ps G h η ρ τ x y (A, u))
        ≤ ∫⁻ u : E 2 × E 1 × E 1, Fe f x A * Fe f y A * ind (Q x y A) *
          (ind (u.1 ∈ wbox 2) * (ind (u.2.1 ∈ J u.1) * ind (u.2.2 ∈ wbox 1))) := lintegral_mono pt
      _ = Fe f x A * Fe f y A * ind (Q x y A) * ∫⁻ u : E 2 × E 1 × E 1,
          (ind (u.1 ∈ wbox 2) * (ind (u.2.1 ∈ J u.1) * ind (u.2.2 ∈ wbox 1))) :=
          lintegral_const_mul' _ _ hfin
      _ ≤ _ := mul_le_mul' le_rfl (pf_gu (fun w ↦ pf_mJ _ _ _ _) fun w ↦ pf_vJ _ _ hδ hh.le)
  have s2 : ∀ A : Mat 3 2, ∑ x ∈ X, ∑ y ∈ X, Fe f x A * Fe f y A * ind (Q x y A) * (4 * (K * 2)) ≤
      ENNReal.ofReal (h ^ (b - ε)) * (4 * (K * 2)) * ind (A ∈ box 3 2 1) := by
    intro A
    by_cases hA : A ∈ box 3 2 1
    · rw [ind_true hA, mul_one]
      simp_rw [← Finset.sum_mul]
      refine mul_le_mul' (pf_sum_mul H A (Φ := fun x y ↦ Q x y A) fun x hx ↦ ?_) le_rfl
      exact pf_inner H.nonneg (H.base_le x hx A) fun y _ hy ↦ hy.1
    · rw [ind_false hA, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_)
      rw [pf_Fe_zero H x hA]; simp
  have hb : 0 ≤ h ^ (b - ε) := Real.rpow_nonneg hh.le _
  have hq : 0 ≤ h / (τ * ρ) := (div_pos hh hδ).le
  calc PI X f (Ps G h η ρ τ)
      ≤ ∑ x ∈ X, ∑ y ∈ X, ∫⁻ A : Mat 3 2,
          Fe f x A * Fe f y A * ind (Q x y A) * (4 * (K * 2)) :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ s1 x hx y hy
    _ ≤ ∫⁻ A : Mat 3 2, ∑ x ∈ X, ∑ y ∈ X,
          Fe f x A * Fe f y A * ind (Q x y A) * (4 * (K * 2)) :=
        (Finset.sum_le_sum fun x _ ↦ pf_sum_int _ X _).trans (pf_sum_int _ X _)
    _ ≤ ∫⁻ A : Mat 3 2, ENNReal.ofReal (h ^ (b - ε)) * (4 * (K * 2)) * ind (A ∈ box 3 2 1) :=
        lintegral_mono s2
    _ = ENNReal.ofReal (h ^ (b - ε)) * (4 * (K * 2)) * volume (box 3 2 1) :=
        lintegral_indS volume pf_mbox _
    _ ≤ ENNReal.ofReal (h ^ (b - ε)) * (4 * (K * 2)) * 64 := mul_le_mul' le_rfl pf_vbox
    _ = ENNReal.ofReal (1024 * (h / (τ * ρ) * h ^ (b - ε))) := by
        rw [show 1024 * (h / (τ * ρ) * h ^ (b - ε)) =
            h ^ (b - ε) * (4 * (2 * h / (τ * ρ) * 2)) * 64 by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hb,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_ofNat, hK]

private lemma pf_tail_join (w v : E 2) (B : Mat 2 2) : tailC (joinA w v B) = B := by
  ext i j
  simp [tailC, joinA]

private lemma pf_mfib1 {g : Mat 3 2 → ℝ} (hg : Measurable g) :
    Measurable fun p : E 2 × E 2 ↦ fib1 g p.1 p.2 := by
  have h1 : Measurable fun p : (E 2 × E 2) × Mat 2 2 ↦ g (joinA p.1.1 p.1.2 p.2) :=
    hg.comp measurable_joinA
  exact h1.stronglyMeasurable.integral_prod_right.measurable

private lemma pf_mfib2 {g : Mat 3 2 → ℝ} (hg : Measurable g) :
    Measurable fun p : (E 2 × E 2) × (E 1 × E 2) ↦ fib2 g p.1.1 p.1.2 p.2.1 p.2.2 := by
  have m1 : Measurable fun r : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
      joinA r.1.2.1 r.1.2.2 r.2 :=
    measurable_joinA.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have m2 : Measurable fun r : ((E 2 × E 2) × (E 1 × E 2)) × Mat 1 2 ↦
      g (joinA r.1.1.1 r.1.1.2 (joinA r.1.2.1 r.1.2.2 r.2)) :=
    hg.comp (measurable_joinA.comp ((measurable_fst.comp measurable_fst).prodMk m1))
  exact m2.stronglyMeasurable.integral_prod_right.measurable

private lemma pf_mAdm {a C c₁ ε R h ρ τ : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hf : ∀ x, Measurable (f x)) (x y : Z 3 2) :
    MeasurableSet {p : (E 2 × E 2) × (E 1 × E 2) |
      AdmP a C c₁ ε R h ρ τ X f x y p.1.1 p.1.2 p.2.1 p.2.2} := by
  have mq : ∀ z : Z 3 2, Measurable fun p : (E 2 × E 2) × (E 1 × E 2) ↦
      ‖quot p.2.1 p.2.2 (quot p.1.1 p.1.2 z)‖ := fun z ↦
    continuous_norm.measurable.comp (measurable_quot.comp (measurable_snd.prodMk
      (measurable_quot.comp (measurable_fst.prodMk measurable_const))))
  have ms : Measurable fun p : (E 2 × E 2) × (E 1 × E 2) ↦
      ∑ y' ∈ X with ‖quot p.2.1 p.2.2 (quot p.1.1 p.1.2 (y' - x))‖ ≤ R * h,
        fib2 (f y') p.1.1 p.1.2 p.2.1 p.2.2 := by
    simp_rw [Finset.sum_filter]
    refine Finset.measurable_fun_sum X fun y' _ ↦ ?_
    exact Measurable.ite (measurableSet_le (mq (y' - x)) measurable_const)
      (pf_mfib2 (hf y')) measurable_const
  have m0 : Measurable fun p : (E 2 × E 2) × (E 1 × E 2) ↦ p.1.1 0 :=
    (pf_mE 0).comp (measurable_fst.comp measurable_fst)
  have md : Measurable fun p : (E 2 × E 2) × (E 1 × E 2) ↦
      |(y - x).1 1 - (y - x).1 0 * p.1.1 0| :=
    continuous_abs.measurable.comp ((m0.const_mul _).const_sub _)
  have m1 : ∀ x, Measurable fun p : (E 2 × E 2) × (E 1 × E 2) ↦ fib1 (f x) p.1.1 p.1.2 := fun x ↦
    (pf_mfib1 (hf x)).comp measurable_fst
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_le measurable_const md).inter
    ((measurableSet_le (mq (y - x)) measurable_const).inter
    ((measurableSet_le measurable_const (pf_mfib2 (hf x))).inter
    ((measurableSet_le measurable_const (pf_mfib2 (hf y))).inter
    ((measurableSet_le ms measurable_const).inter
    ((measurableSet_le (m1 x) measurable_const).inter
      (measurableSet_le (m1 y) measurable_const))))))))

private lemma pf_fib2_le {g : Mat 3 2 → ℝ} (hg : ∀ A, 0 ≤ g A) (w v : E 2) (q : E 1) (v' : E 2) :
    ENNReal.ofReal (fib2 g w v q v') ≤
      ∫⁻ c : Mat 1 2, ENNReal.ofReal (g (joinA w v (joinA q v' c))) := by
  unfold fib2
  by_cases hi : Integrable fun c : Mat 1 2 ↦ g (joinA w v (joinA q v' c))
  · exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun c ↦ hg _)).le
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    simp

/-- The slopes over a second plane through the same line, integrated against a new matrix. -/
private lemma pf_flag {φ : Mat 3 2 → ℝ} (hφ : Measurable φ) (h0 : ∀ A, 0 ≤ φ A) (w : E 2)
    {q q' : E 1} (hq : q 0 ≠ q' 0) {Ad Bi : E 2 → E 2 → Prop}
    (mAd : MeasurableSet {p : E 2 × E 2 | Ad p.1 p.2})
    (mBi : MeasurableSet {p : E 2 × E 2 | Bi p.1 p.2}) :
    ∫⁻ A : Mat 3 2, ENNReal.ofReal (fib2 φ w (slope A w) q' (slope (tailC A) q')) *
        ind (Ad (slope A w) (slope (tailC A) q)) * ind (Bi (slope A w) (slope (tailC A) q')) ≤
      ENNReal.ofReal (|q 0 - q' 0|⁻¹ ^ 2) * ∫⁻ B : Mat 3 2, ENNReal.ofReal (φ B) *
        volume {v₁ : E 2 | Ad (slope B w) v₁} * ind (Bi (slope B w) (slope (tailC B) q')) := by
  have mf : Measurable fun p : E 2 × E 2 ↦ ENNReal.ofReal (fib2 φ w p.1 q' p.2) :=
    ((pf_mfib2 hφ).comp ((measurable_const.prodMk measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))).ennreal_ofReal
  have iAd : Measurable fun p : E 2 × E 2 ↦ ind (Ad p.1 p.2) := measurable_ind mAd
  have iBi : Measurable fun p : E 2 × E 2 ↦ ind (Bi p.1 p.2) := measurable_ind mBi
  have m12 : Measurable fun p : E 2 × E 2 × E 2 ↦ (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have m13 : Measurable fun p : E 2 × E 2 × E 2 ↦ (p.1, p.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have k := lintegral_flag w q q' hq
    (fun v v₁ v₂ ↦ ENNReal.ofReal (fib2 φ w v q' v₂) * ind (Ad v v₁) * ind (Bi v v₂))
    (((mf.comp m13).mul (iAd.comp m12)).mul (iBi.comp m13))
  refine k.le.trans (mul_le_mul' le_rfl ?_)
  -- the measure of the admissible slopes
  set Vo : E 2 → ℝ≥0∞ := fun v ↦ volume {v₁ : E 2 | Ad v v₁} with hVo
  have mVo : Measurable Vo := measurable_measure_prodMk_left mAd
  have ms : ∀ v : E 2, MeasurableSet {v₁ : E 2 | Ad v v₁} := fun v ↦ measurable_prodMk_left mAd
  have msl : Measurable fun B : Mat 3 2 ↦ slope B w :=
    pf_mslope.comp (measurable_id.prodMk measurable_const)
  have msl' : Measurable fun B : Mat 3 2 ↦ slope (tailC B) q' :=
    pf_mslope.comp (pf_mtail.prodMk measurable_const)
  have msl1 : Measurable fun B : Mat 2 2 ↦ slope B q' :=
    pf_mslope.comp (measurable_id.prodMk measurable_const)
  have mjo : ∀ v : E 2, Measurable fun B : Mat 2 2 ↦ joinA w v B := fun v ↦
    measurable_joinA.comp
      ((measurable_const : Measurable fun _ : Mat 2 2 ↦ (w, v)).prodMk measurable_id)
  set Ψ : Mat 3 2 → ℝ≥0∞ := fun B ↦ ENNReal.ofReal (φ B) * Vo (slope B w) *
    ind (Bi (slope B w) (slope (tailC B) q')) with hΨ
  have mΨ : Measurable Ψ :=
    (hφ.ennreal_ofReal.mul (mVo.comp msl)).mul (iBi.comp (msl.prodMk msl'))
  have s1 : ∀ v : E 2, ∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2,
      ENNReal.ofReal (fib2 φ w v q' v₂) * ind (Ad v v₁) * ind (Bi v v₂) ≤
      ∫⁻ B : Mat 2 2, Ψ (joinA w v B) := by
    intro v
    have mg : Measurable fun B : Mat 2 2 ↦
        ENNReal.ofReal (φ (joinA w v B)) * ind (Bi v (slope B q')) :=
      ((hφ.comp (mjo v)).ennreal_ofReal).mul (iBi.comp (measurable_const.prodMk msl1))
    have t1 : ∫⁻ v₂ : E 2, ENNReal.ofReal (fib2 φ w v q' v₂) * ind (Bi v v₂) ≤
        ∫⁻ B : Mat 2 2, ENNReal.ofReal (φ (joinA w v B)) * ind (Bi v (slope B q')) := by
      rw [← lintegral_joinA q' _ mg]
      refine lintegral_mono fun v₂ ↦ ?_
      simp_rw [slope_joinA]
      rw [lintegral_mul_const' _ _ (ind_ne_top _)]
      exact mul_le_mul' (pf_fib2_le h0 w v q' v₂) le_rfl
    have mr : Measurable fun v₂ : E 2 ↦ ENNReal.ofReal (fib2 φ w v q' v₂) * ind (Bi v v₂) :=
      (mf.mul iBi).comp measurable_prodMk_left
    have t2 : ∀ v₁ : E 2, ∫⁻ v₂ : E 2,
        ENNReal.ofReal (fib2 φ w v q' v₂) * ind (Ad v v₁) * ind (Bi v v₂) =
        (∫⁻ v₂ : E 2, ENNReal.ofReal (fib2 φ w v q' v₂) * ind (Bi v v₂)) * ind (Ad v v₁) := by
      intro v₁
      rw [← lintegral_mul_const _ mr]
      exact lintegral_congr fun v₂ ↦ mul_right_comm _ _ _
    calc ∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2,
          ENNReal.ofReal (fib2 φ w v q' v₂) * ind (Ad v v₁) * ind (Bi v v₂)
        = ∫⁻ v₁ : E 2, (∫⁻ v₂ : E 2, ENNReal.ofReal (fib2 φ w v q' v₂) * ind (Bi v v₂)) *
            ind (Ad v v₁) := lintegral_congr t2
      _ = (∫⁻ v₂ : E 2, ENNReal.ofReal (fib2 φ w v q' v₂) * ind (Bi v v₂)) * Vo v :=
          lintegral_ind volume (p := fun v₁ ↦ Ad v v₁) (ms v) _
      _ ≤ (∫⁻ B : Mat 2 2, ENNReal.ofReal (φ (joinA w v B)) * ind (Bi v (slope B q'))) * Vo v :=
          mul_le_mul' t1 le_rfl
      _ = ∫⁻ B : Mat 2 2, Ψ (joinA w v B) := by
          rw [← lintegral_mul_const _ mg]
          refine lintegral_congr fun B ↦ ?_
          simp only [hΨ, slope_joinA, pf_tail_join]
          exact mul_right_comm _ _ _
  calc ∫⁻ v : E 2, ∫⁻ v₁ : E 2, ∫⁻ v₂ : E 2,
        ENNReal.ofReal (fib2 φ w v q' v₂) * ind (Ad v v₁) * ind (Bi v v₂)
      ≤ ∫⁻ v : E 2, ∫⁻ B : Mat 2 2, Ψ (joinA w v B) := lintegral_mono s1
    _ = ∫⁻ B : Mat 3 2, Ψ B := lintegral_joinA w Ψ mΨ

private lemma pf_mPs {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)} {h η ρ τ : ℝ} {x y : Z 3 2}
    (hx : MeasurableSet (G x)) (hy : MeasurableSet (G y)) :
    MeasurableSet {t : Om | Ps G h η ρ τ x y t} :=
  (pf_mBa hx hy).inter ((MeasurableSet.const (ρ ≤ ‖y - x‖)).inter
    ((MeasurableSet.const (‖y - x‖ ≤ 2 * ρ)).inter
      (measurableSet_le measurable_const (pf_mDe (y - x)))))

/-- The selected pairs satisfy the conditions of the count. -/
private lemma pf_adm {b a C l c₁ ε η R h ρ τ τ' : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)} (hρ : 0 < ρ) (hτ : τ' ≤ τ)
    (H : PlaneScale b a C l c₁ ε η R h X f G) {x y : Z 3 2} (hx : x ∈ X) (hy : y ∈ X)
    {A : Mat 3 2} {w : E 2} {q q' : E 1} (ht : Ps G h η ρ τ x y (A, (w, (q, q')))) :
    AdmP a C c₁ ε R h ρ τ' X f x y w (slope A w) q (slope (tailC A) q) := by
  have hh := H.h_pos
  have gx : (A, w, q) ∈ G x := ht.1.1.1
  have gy : (A, w, q) ∈ G y := ht.1.2.1.1
  have hT : ‖quot q (slope (tailC A) q) (quot w (slope A w) (y - x))‖ ≤ h := ht.1.2.2
  have hD : τ * ρ ≤ |(y - x).1 1 - (y - x).1 0 * w 0| := ht.2.2.2
  have b1 := H.good_fib x hx _ gx
  have b2 := H.good_fib y hy _ gy
  have b3 := H.good_base x hx _ gx
  have b4 := H.good_line x hx _ gx
  have b5 := H.good_line y hy _ gy
  dsimp only at b1 b2 b3 b4 b5
  unfold AdmP
  exact ⟨ht.2.1, ht.2.2.1, (mul_le_mul_of_nonneg_right hτ hρ.le).trans hD,
    hT.trans (by linarith), b1, b2, b3, b4, b5⟩

/-- The mass of one matrix is at most the ball bound. -/
private lemma pf_f_le {b a C l c₁ ε η R h : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)}
    (H : PlaneScale b a C l c₁ ε η R h X f G) {x : Z 3 2} (hx : x ∈ X) (A : Mat 3 2) :
    f x A ≤ h ^ (3.492 - ε) := by
  have hh := H.h_pos
  have k := H.ball_le x hx A h le_rfl H.h_lt.le
  have e : h ^ (-ε) * h ^ (3.492 : ℝ) = h ^ (3.492 - ε) := by
    rw [← Real.rpow_add hh]; congr 1; ring
  rw [e] at k
  refine le_trans (Finset.single_le_sum (f := fun y ↦ f y A) (fun y _ ↦ H.nonneg y A) ?_) k
  rw [Finset.mem_filter]
  exact ⟨hx, by rw [sub_self, norm_zero]; exact hh.le⟩

/-- Two masses against one fiber over the second plane. -/
private lemma pf_two_masses {b a C l c₁ ε η R h : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)}
    (H : PlaneScale b a C l c₁ ε η R h X f G) {x y : Z 3 2} (hx : x ∈ X) (hy : y ∈ X)
    {A : Mat 3 2} {w : E 2} {q : E 1} (hG : (A, w, q) ∈ G x) :
    Fe f x A * Fe f y A ≤ ENNReal.ofReal (h ^ (2 * 3.492 - C - 3 * ε)) *
      ENNReal.ofReal (fib2 (f x) w (slope A w) q (slope (tailC A) q)) := by
  have hh := H.h_pos
  have k1 := pf_f_le H hx A
  have k2 := pf_f_le H hy A
  have k3 : h ^ (C + ε) ≤ fib2 (f x) w (slope A w) q (slope (tailC A) q) := H.good_fib x hx _ hG
  have e : h ^ (3.492 - ε) * h ^ (3.492 - ε) = h ^ (2 * 3.492 - C - 3 * ε) * h ^ (C + ε) := by
    rw [← Real.rpow_add hh, ← Real.rpow_add hh]; congr 1; ring
  unfold Fe
  rw [← ENNReal.ofReal_mul (H.nonneg x A), ← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc f x A * f y A ≤ h ^ (3.492 - ε) * h ^ (3.492 - ε) :=
        mul_le_mul k1 k2 (H.nonneg y A) (Real.rpow_nonneg hh.le _)
    _ = h ^ (2 * 3.492 - C - 3 * ε) * h ^ (C + ε) := e
    _ ≤ _ := mul_le_mul_of_nonneg_left k3 (Real.rpow_nonneg hh.le _)

/-- The integrand of `freshP` for one second plane. -/
private noncomputable def Fr (a C c₁ ε R h ρ τ : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
    (x y : Z 3 2) (w : E 2) (q q' : E 1) (B : Mat 3 2) : ℝ≥0∞ :=
  ENNReal.ofReal (f x B) * volume {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w (slope B w) q v'} *
    ind (h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q' (slope (tailC B) q'))

/-- Step 7 for a fixed line direction and two fixed planes. -/
private lemma pf_new_pt {b a C l c₁ ε η R h ρ τ τ' : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)} (hρ : 0 < ρ) (hτ : τ' ≤ τ)
    (H : PlaneScale b a C l c₁ ε η R h X f G) {x y : Z 3 2} (hx : x ∈ X) (hy : y ∈ X)
    (w : E 2) (q q' : E 1) :
    ∫⁻ A : Mat 3 2, Fe f x A * Fe f y A * ind (Ps G h η ρ τ x y (A, (w, (q, q')))) ≤
      ENNReal.ofReal (64000000 * h ^ (2 * 3.492 - C - 3 * ε - 2 * η)) *
        (ind (w ∈ wbox 2) * (ind (q ∈ wbox 1) * (ind (q' ∈ wbox 1) *
          ∫⁻ B : Mat 3 2, Fr a C c₁ ε R h ρ τ' X f x y w q q' B))) := by
  have hh := H.h_pos
  by_cases hex : ∃ A : Mat 3 2, Ps G h η ρ τ x y (A, (w, (q, q')))
  swap
  · have : ∀ A : Mat 3 2, Fe f x A * Fe f y A * ind (Ps G h η ρ τ x y (A, (w, (q, q')))) = 0 :=
      fun A ↦ by rw [ind_false fun hP ↦ hex ⟨A, hP⟩, mul_zero]
    simp [this]
  obtain ⟨A₀, hA₀⟩ := hex
  have d := pf_Fl_dir H hx hA₀.1.1
  have dq : h ^ η / 8000 ≤ |q 0 - q' 0| := hA₀.1.1.2.2
  have hp : 0 < h ^ η := Real.rpow_pos_of_pos hh η
  have hqq : 0 < |q 0 - q' 0| := lt_of_lt_of_le (by positivity) dq
  have hne : q 0 ≠ q' 0 := sub_ne_zero.1 (abs_pos.1 hqq)
  rw [ind_true d.1, ind_true d.2.1, ind_true d.2.2, one_mul, one_mul, one_mul]
  set Ad : E 2 → E 2 → Prop := fun v v₁ ↦ AdmP a C c₁ ε R h ρ τ' X f x y w v q v₁ with hAd
  set Bi : E 2 → E 2 → Prop := fun v v₂ ↦ h ^ (C + ε) ≤ fib2 (f y) w v q' v₂ with hBi
  have mAd : MeasurableSet {p : E 2 × E 2 | Ad p.1 p.2} :=
    ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
      (pf_mAdm (a := a) (C := C) (c₁ := c₁) (ε := ε) (R := R) (h := h) (ρ := ρ) (τ := τ') (X := X)
        H.meas x y)
  have mBi : MeasurableSet {p : E 2 × E 2 | Bi p.1 p.2} :=
    measurableSet_le measurable_const ((pf_mfib2 (H.meas y)).comp
      ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))
  set κ : ℝ := h ^ (2 * 3.492 - C - 3 * ε) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hh _
  have pt : ∀ A : Mat 3 2, Fe f x A * Fe f y A * ind (Ps G h η ρ τ x y (A, (w, (q, q')))) ≤
      ENNReal.ofReal κ * (ENNReal.ofReal (fib2 (f x) w (slope A w) q' (slope (tailC A) q')) *
        ind (Ad (slope A w) (slope (tailC A) q)) * ind (Bi (slope A w) (slope (tailC A) q'))) := by
    intro A
    by_cases hP : Ps G h η ρ τ x y (A, (w, (q, q')))
    swap
    · rw [ind_false hP, mul_zero]; simp
    have i1 : Ad (slope A w) (slope (tailC A) q) := pf_adm hρ hτ H hx hy hP
    have i2 : Bi (slope A w) (slope (tailC A) q') := H.good_fib y hy _ hP.1.2.1.2.1
    rw [ind_true hP, ind_true i1, ind_true i2, mul_one, mul_one, mul_one]
    exact pf_two_masses H hx hy hP.1.1.2.1
  have r1 : |q 0 - q' 0|⁻¹ ^ 2 ≤ 64000000 * h ^ (-(2 * η)) := by
    have e1 : h ^ (-(2 * η)) = (h ^ η)⁻¹ ^ 2 := by
      rw [Real.rpow_neg hh.le, two_mul, Real.rpow_add hh, inv_pow, sq]
    have e2 : |q 0 - q' 0|⁻¹ ≤ 8000 * (h ^ η)⁻¹ := by
      calc |q 0 - q' 0|⁻¹ ≤ (h ^ η / 8000)⁻¹ := inv_anti₀ (by positivity) dq
        _ = 8000 * (h ^ η)⁻¹ := by rw [inv_div, div_eq_mul_inv]
    calc |q 0 - q' 0|⁻¹ ^ 2 ≤ (8000 * (h ^ η)⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) e2 2
      _ = 64000000 * h ^ (-(2 * η)) := by rw [e1]; ring
  have r2 : κ * |q 0 - q' 0|⁻¹ ^ 2 ≤ 64000000 * h ^ (2 * 3.492 - C - 3 * ε - 2 * η) := by
    calc κ * |q 0 - q' 0|⁻¹ ^ 2 ≤ κ * (64000000 * h ^ (-(2 * η))) :=
          mul_le_mul_of_nonneg_left r1 hκ0.le
      _ = 64000000 * (κ * h ^ (-(2 * η))) := by ring
      _ = _ := by rw [hκ, ← Real.rpow_add hh]; rfl
  calc ∫⁻ A : Mat 3 2, Fe f x A * Fe f y A * ind (Ps G h η ρ τ x y (A, (w, (q, q'))))
      ≤ ∫⁻ A : Mat 3 2, ENNReal.ofReal κ *
          (ENNReal.ofReal (fib2 (f x) w (slope A w) q' (slope (tailC A) q')) *
          ind (Ad (slope A w) (slope (tailC A) q)) * ind (Bi (slope A w) (slope (tailC A) q'))) :=
        lintegral_mono pt
    _ = ENNReal.ofReal κ *
          ∫⁻ A : Mat 3 2, ENNReal.ofReal (fib2 (f x) w (slope A w) q' (slope (tailC A) q')) *
          ind (Ad (slope A w) (slope (tailC A) q)) * ind (Bi (slope A w) (slope (tailC A) q')) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal κ * (ENNReal.ofReal (|q 0 - q' 0|⁻¹ ^ 2) *
          ∫⁻ B : Mat 3 2, Fr a C c₁ ε R h ρ τ' X f x y w q q' B) :=
        mul_le_mul' le_rfl (pf_flag (H.meas x) (H.nonneg x) w hne mAd mBi)
    _ = ENNReal.ofReal (κ * |q 0 - q' 0|⁻¹ ^ 2) *
          ∫⁻ B : Mat 3 2, Fr a C c₁ ε R h ρ τ' X f x y w q q' B := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hκ0.le]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal r2) le_rfl

/-- Integration over the second plane. -/
private lemma pf_Fr_int {a C c₁ ε R h ρ τ : ℝ} {X : Finset (Z 3 2)} {f : Z 3 2 → Mat 3 2 → ℝ}
    (hf : ∀ x, Measurable (f x)) (x y : Z 3 2) (w : E 2) (q : E 1) :
    ∫⁻ q' : E 1, ind (q' ∈ wbox 1) * ∫⁻ B : Mat 3 2, Fr a C c₁ ε R h ρ τ X f x y w q q' B =
      ∫⁻ B : Mat 3 2, ENNReal.ofReal (f x B) *
        volume {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w (slope B w) q v'} *
        volume {q' : E 1 | q' ∈ wbox 1 ∧
          h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q' (slope (tailC B) q')} := by
  have msl : Measurable fun B : Mat 3 2 ↦ slope B w :=
    pf_mslope.comp (measurable_id.prodMk measurable_const)
  have mset : MeasurableSet {p : Mat 3 2 × E 2 |
      AdmP a C c₁ ε R h ρ τ X f x y w (slope p.1 w) q p.2} :=
    ((measurable_const.prodMk (msl.comp measurable_fst)).prodMk
      (measurable_const.prodMk measurable_snd)) (pf_mAdm hf x y)
  have mV : Measurable fun B : Mat 3 2 ↦
      volume {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w (slope B w) q v'} :=
    measurable_measure_prodMk_left mset
  set V : Mat 3 2 → ℝ≥0∞ := fun B ↦ ENNReal.ofReal (f x B) *
    volume {v' : E 2 | AdmP a C c₁ ε R h ρ τ X f x y w (slope B w) q v'} with hV
  have mV' : Measurable V := (hf x).ennreal_ofReal.mul mV
  have msl2 : Measurable fun p : E 1 × Mat 3 2 ↦ slope (tailC p.2) p.1 :=
    pf_mslope.comp ((pf_mtail.comp measurable_snd).prodMk measurable_fst)
  have mS : MeasurableSet {p : E 1 × Mat 3 2 | p.1 ∈ wbox 1 ∧
      h ^ (C + ε) ≤ fib2 (f y) w (slope p.2 w) p.1 (slope (tailC p.2) p.1)} :=
    (measurable_fst (pf_mwbox 1)).inter (measurableSet_le measurable_const
      ((pf_mfib2 (hf y)).comp ((measurable_const.prodMk (msl.comp measurable_snd)).prodMk
        (measurable_fst.prodMk msl2))))
  have mJ : Measurable (Function.uncurry fun (q' : E 1) (B : Mat 3 2) ↦ V B *
      ind (q' ∈ wbox 1 ∧ h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q' (slope (tailC B) q'))) :=
    (mV'.comp measurable_snd).mul (measurable_ind mS)
  calc ∫⁻ q' : E 1, ind (q' ∈ wbox 1) * ∫⁻ B : Mat 3 2, Fr a C c₁ ε R h ρ τ X f x y w q q' B
      = ∫⁻ q' : E 1, ∫⁻ B : Mat 3 2, V B *
          ind (q' ∈ wbox 1 ∧ h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q' (slope (tailC B) q')) := by
        refine lintegral_congr fun q' ↦ ?_
        rw [← lintegral_const_mul' _ _ (ind_ne_top _)]
        refine lintegral_congr fun B ↦ ?_
        unfold Fr
        by_cases h1 : q' ∈ wbox 1
        · rw [ind_true h1, one_mul]
          simp only [h1, true_and, hV]
        · rw [ind_false h1, zero_mul, ind_false fun h2 ↦ h1 h2.1, mul_zero]
    _ = ∫⁻ B : Mat 3 2, ∫⁻ q' : E 1, V B *
          ind (q' ∈ wbox 1 ∧ h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q' (slope (tailC B) q')) :=
        lintegral_lintegral_swap mJ.aemeasurable
    _ = _ := by
        refine lintegral_congr fun B ↦ ?_
        exact lintegral_ind volume (p := fun q' : E 1 ↦ q' ∈ wbox 1 ∧
          h ^ (C + ε) ≤ fib2 (f y) w (slope B w) q' (slope (tailC B) q'))
          (measurable_prodMk_right mS) (V B)

private lemma pf_set {n : ℕ} (F : E n → ℝ≥0∞) :
    ∫⁻ w : E n, ind (w ∈ wbox n) * F w = ∫⁻ w in wbox n, F w := by
  rw [← lintegral_indicator (pf_mwbox n)]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w ∈ wbox n
  · rw [ind_true hw, one_mul, Set.indicator_of_mem hw]
  · rw [ind_false hw, zero_mul, Set.indicator_of_notMem hw]

/-- Step 7: the new matrix. Uses `lintegral_flag` and `lintegral_joinA`. -/
private lemma pf_new : ∃ c : ℝ, 0 < c ∧
    ∀ (b a C l c₁ ε η R h ρ τ τ' : ℝ) (X : Finset (Z 3 2)) (f : Z 3 2 → Mat 3 2 → ℝ)
      (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)), 0 < ρ → τ' ≤ τ →
      PlaneScale b a C l c₁ ε η R h X f G →
      PI X f (Ps G h η ρ τ) ≤ ENNReal.ofReal (c * h ^ (2 * 3.492 - C - 3 * ε - 2 * η)) *
        freshP a C c₁ ε R h ρ τ' X f := by
  refine ⟨64000000, by norm_num, fun b a C l c₁ ε η R h ρ τ τ' X f G hρ hτ H ↦ ?_⟩
  unfold PI freshP
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  set K : ℝ≥0∞ := ENNReal.ofReal (64000000 * h ^ (2 * 3.492 - C - 3 * ε - 2 * η)) with hK
  have hKt : K ≠ ∞ := ENNReal.ofReal_ne_top
  have mF : Measurable fun t : Om ↦ Fe f x t.1 * Fe f y t.1 * ind (Ps G h η ρ τ x y t) :=
    pf_mterm H.meas (pf_mPs (H.good_meas x hx) (H.good_meas y hy))
  have e1 : ∫⁻ t : Om, Fe f x t.1 * Fe f y t.1 * ind (Ps G h η ρ τ x y t) =
      ∫⁻ u : E 2 × E 1 × E 1, ∫⁻ A : Mat 3 2,
        Fe f x A * Fe f y A * ind (Ps G h η ρ τ x y (A, u)) :=
    lintegral_prod_symm _ mF.aemeasurable
  set I : E 2 → E 1 → E 1 → ℝ≥0∞ := fun w q q' ↦
    ∫⁻ B : Mat 3 2, Fr a C c₁ ε R h ρ τ' X f x y w q q' B with hI
  rw [e1]
  calc ∫⁻ u : E 2 × E 1 × E 1, ∫⁻ A : Mat 3 2,
        Fe f x A * Fe f y A * ind (Ps G h η ρ τ x y (A, u))
      ≤ ∫⁻ u : E 2 × E 1 × E 1, K * (ind (u.1 ∈ wbox 2) * (ind (u.2.1 ∈ wbox 1) *
          (ind (u.2.2 ∈ wbox 1) * I u.1 u.2.1 u.2.2))) :=
        lintegral_mono fun u ↦ pf_new_pt hρ hτ H hx hy u.1 u.2.1 u.2.2
    _ = K * ∫⁻ u : E 2 × E 1 × E 1, ind (u.1 ∈ wbox 2) * (ind (u.2.1 ∈ wbox 1) *
          (ind (u.2.2 ∈ wbox 1) * I u.1 u.2.1 u.2.2)) := lintegral_const_mul' _ _ hKt
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ((lintegral_prod_le _).trans ?_)
        rw [← pf_set]
        refine lintegral_mono fun w ↦ ?_
        refine (lintegral_const_mul' (ind (w ∈ wbox 2)) _ (ind_ne_top _)).le.trans ?_
        refine mul_le_mul' le_rfl ((lintegral_prod_le _).trans ?_)
        rw [← pf_set]
        refine lintegral_mono fun q ↦ ?_
        refine (lintegral_const_mul' (ind (q ∈ wbox 1)) _ (ind_ne_top _)).le.trans ?_
        exact mul_le_mul' le_rfl (pf_Fr_int H.meas x y w q).le

/-- Step 5: one dyadic distance. -/
private lemma pf_split {b a C l c₁ ε η R h τ : ℝ} {X : Finset (Z 3 2)}
    {f : Z 3 2 → Mat 3 2 → ℝ} {G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)}
    (H : PlaneScale b a C l c₁ ε η R h X f G) {r : ℝ} (hr : 0 < r) (hr16 : 16 * h ≤ r)
    (hτ : 0 < τ) {n : ℕ} (hn : 2 * R ≤ 2 * ((2 : ℝ) ^ n * r)) :
    PI X f (Ba G h η) ≤ (PI X f (fun x y t ↦ Ba G h η x y t ∧ ‖y - x‖ ≤ r) +
      PI X f (fun x y t ↦ Ba G h η x y t ∧ 16 * h ≤ ‖y - x‖ ∧ De (y - x) t < τ * ‖y - x‖)) +
      ∑ j ∈ Finset.range (n + 2), PI X f (Ps G h η ((2 : ℝ) ^ j * r) τ) := by
  have mB : ∀ x ∈ X, ∀ y ∈ X, MeasurableSet {t : Om | Ba G h η x y t} := fun x hx y hy ↦
    pf_mBa (H.good_meas x hx) (H.good_meas y hy)
  have mP : ∀ j : ℕ, ∀ x ∈ X, ∀ y ∈ X,
      MeasurableSet {t : Om | Ps G h η ((2 : ℝ) ^ j * r) τ x y t} := fun j x hx y hy ↦
    (mB x hx y hy).inter ((MeasurableSet.const ((2 : ℝ) ^ j * r ≤ ‖y - x‖)).inter
      ((MeasurableSet.const (‖y - x‖ ≤ 2 * ((2 : ℝ) ^ j * r))).inter
        (measurableSet_le measurable_const (pf_mDe (y - x)))))
  rw [add_assoc]
  refine (PI_or H.meas (Φ₁ := fun x y t ↦ Ba G h η x y t ∧ ‖y - x‖ ≤ r)
    (Φ₂ := fun x y t ↦ (Ba G h η x y t ∧ 16 * h ≤ ‖y - x‖ ∧ De (y - x) t < τ * ‖y - x‖) ∨
      ∃ j < n + 2, Ps G h η ((2 : ℝ) ^ j * r) τ x y t) ?_
    (fun x hx y hy ↦ (mB x hx y hy).inter (MeasurableSet.const (‖y - x‖ ≤ r)))).trans
    (add_le_add le_rfl ?_)
  · intro x hx y hy t ht
    by_cases h1 : ‖y - x‖ ≤ r
    · exact Or.inl ⟨ht, h1⟩
    refine Or.inr ?_
    have h1' : r ≤ ‖y - x‖ := (not_le.1 h1).le
    by_cases h2 : De (y - x) t < τ * ‖y - x‖
    · exact Or.inl ⟨ht, hr16.trans h1', h2⟩
    refine Or.inr ?_
    obtain ⟨j, hj1, hj2⟩ := pf_dyad hr h1'
    have hd : ‖y - x‖ ≤ 2 * R := by
      have := norm_sub_le y x
      linarith [H.bounded x hx, H.bounded y hy]
    refine ⟨j, ?_, ht, hj1, hj2, ?_⟩
    · by_contra hc
      have hc' : n + 2 ≤ j := not_lt.1 hc
      have e1 : (2 : ℝ) ^ (n + 2) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hc'
      have e2 := mul_le_mul_of_nonneg_right e1 hr.le
      have e3 : 0 < (2 : ℝ) ^ n * r := by positivity
      have e4 : (2 : ℝ) ^ (n + 2) * r = 4 * ((2 : ℝ) ^ n * r) := by ring
      linarith
    · exact (mul_le_mul_of_nonneg_left hj1 hτ.le).trans (not_lt.1 h2)
  · refine (PI_or H.meas
      (Φ₁ := fun x y t ↦ Ba G h η x y t ∧ 16 * h ≤ ‖y - x‖ ∧ De (y - x) t < τ * ‖y - x‖)
      (Φ₂ := fun x y t ↦ ∃ j < n + 2, Ps G h η ((2 : ℝ) ^ j * r) τ x y t)
      (fun x _ y _ t ht ↦ ht)
      (fun x hx y hy ↦ (mB x hx y hy).inter ((MeasurableSet.const (16 * h ≤ ‖y - x‖)).inter
        (measurableSet_lt (pf_mDe (y - x)) measurable_const)))).trans
      (add_le_add le_rfl (PI_ex H.meas (fun j ↦ Ps G h η ((2 : ℝ) ^ j * r) τ) mP (n + 2)))

theorem plane_fresh : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ ε : ℝ, 0 < ε → K₀ * ε ≤ 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ ε →
    ∀ R : ℝ, 10 ≤ R → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (b a C l c₁ h : ℝ) (X : Finset (Z 3 2))
      (f : Z 3 2 → Mat 3 2 → ℝ) (G : Z 3 2 → Set (Mat 3 2 × E 2 × E 1)), h < h₀ →
      19 / 10 ≤ b → b ≤ 2 → 0 ≤ a → a ≤ 3 → 0 ≤ C → C ≤ 10 → 1 / 10 ≤ l → l ≤ 5 → 0 ≤ c₁ → c₁ ≤ 10 →
      PlaneScale b a C l c₁ ε η R h X f G →
      ∃ ρ : ℝ, h ^ (99 / 100 : ℝ) ≤ ρ ∧ ρ ≤ 4 * R ∧ h ^ (3.492 - l - b + K₀ * ε) ≤ h / ρ ∧
        ENNReal.ofReal (h ^ (C - 3.492 - l + K₀ * ε)) ≤
          freshP a C c₁ ε R h ρ (h ^ (K₀ * ε)) X f := by
  obtain ⟨C₃, hC₃, near⟩ := pf_near
  obtain ⟨C₄, hC₄, line⟩ := pf_line
  obtain ⟨C₆, hC₆, base⟩ := pf_base
  obtain ⟨C₇, hC₇, new⟩ := pf_new
  refine ⟨100, by norm_num, fun ε hε hεs η hη hηε R hR ↦ ?_⟩
  obtain ⟨c, hc, pairs⟩ := pf_pairs hR
  obtain ⟨CJ, hCJ, hJ⟩ := pf_J hε hR
  set c₃ : ℝ := c / (8 * CJ) with hc₃
  have hc₃0 : 0 < c₃ := by positivity
  have p3 : 0 < 4 * C₃ / c := by positivity
  have p4 : 0 < 4 * C₄ / c := by positivity
  have p6 : 0 < C₆ / c₃ := by positivity
  have p7 : 0 < C₇ / c₃ := by positivity
  obtain ⟨h₀, hh₀, small⟩ := pf_small (M := 16 + 4 * C₃ / c + 4 * C₄ / c + C₆ / c₃ + C₇ / c₃) hε
    (by linarith)
  refine ⟨h₀, hh₀, fun b a C l c₁ h X f G hlt hb1 hb2 _ _ _ _ hl1 hl2 _ _ H ↦ ?_⟩
  have hh : 0 < h := H.h_pos
  have h1 : h < 1 := H.h_lt
  have sm := small h hh hlt
  have hpε : 0 < h ^ ε := Real.rpow_pos_of_pos hh ε
  have ab : ∀ {M p q : ℝ}, 0 ≤ M → M ≤ 16 + 4 * C₃ / c + 4 * C₄ / c + C₆ / c₃ + C₇ / c₃ →
      p + ε ≤ q → M * h ^ q ≤ h ^ p := fun {M p q} hM0 hM hpq ↦
    pf_absorb hh h1.le hM0 ((mul_le_mul_of_nonneg_right hM hpε.le).trans sm) hpq
  set r : ℝ := h ^ (99 / 100 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hh _
  have hr1 : r ≤ 1 := Real.rpow_le_one hh.le h1.le (by norm_num)
  have hr16 : 16 * h ≤ r := by
    have := ab (M := 16) (p := 99 / 100) (q := 1) (by norm_num) (by linarith) (by linarith)
    rwa [Real.rpow_one] at this
  set τ : ℝ := h ^ (7 * ε) with hτd
  have hτ : 0 < τ := Real.rpow_pos_of_pos hh _
  have hτ16 : τ ≤ 1 / 16 := by
    have := ab (M := 16) (p := 0) (q := 7 * ε) (by norm_num) (by linarith) (by linarith)
    rw [Real.rpow_zero] at this
    linarith
  obtain ⟨n, hn1, hn2⟩ := pf_dyad hr0 (show r ≤ 2 * R by linarith)
  set U : ℝ := h ^ (3.492 - l + 5 * ε) with hU
  have hU0 : 0 < U := Real.rpow_pos_of_pos hh _
  -- the lower bound for all pairs
  have a1 : ENNReal.ofReal (c * U) ≤ PI X f (Ba G h η) := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (pairs b a C l c₁ ε η h X f G H)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh h1.le (by linarith)) hc.le
  -- the discarded pairs
  have a2 : PI X f (fun x y t ↦ Ba G h η x y t ∧ ‖y - x‖ ≤ r) ≤ ENNReal.ofReal (c / 4 * U) := by
    refine (near b a C l c₁ ε η R h r X f G (by linarith) hr1 H).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have e : h ^ (-ε) * r ^ (3.492 : ℝ) = h ^ (-ε + 99 / 100 * 3.492) := by
      rw [hr, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
    have k := ab (M := 4 * C₃ / c) (p := 3.492 - l + 5 * ε) (q := -ε + 99 / 100 * 3.492) p3.le
      (by linarith) (by linarith)
    rw [e]
    calc C₃ * h ^ (-ε + 99 / 100 * 3.492)
        = c / 4 * (4 * C₃ / c * h ^ (-ε + 99 / 100 * 3.492)) := by field_simp
      _ ≤ c / 4 * U := mul_le_mul_of_nonneg_left k (by positivity)
  have a3 : PI X f (fun x y t ↦ Ba G h η x y t ∧ 16 * h ≤ ‖y - x‖ ∧
      De (y - x) t < τ * ‖y - x‖) ≤ ENNReal.ofReal (c / 4 * U) := by
    refine (line b a C l c₁ ε η R h τ X f G hR hτ hτ16 H).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : τ * h ^ (3.492 - l - ε) = h ^ (7 * ε + (3.492 - l - ε)) := by
      rw [hτd, ← Real.rpow_add hh]
    have k := ab (M := 4 * C₄ / c) (p := 3.492 - l + 5 * ε) (q := 7 * ε + (3.492 - l - ε)) p4.le
      (by linarith) (by linarith)
    rw [e]
    calc C₄ * h ^ (7 * ε + (3.492 - l - ε))
        = c / 4 * (4 * C₄ / c * h ^ (7 * ε + (3.492 - l - ε))) := by field_simp
      _ ≤ c / 4 * U := mul_le_mul_of_nonneg_left k (by positivity)
  -- one scale
  set B : ℝ := c₃ * h ^ (3.492 - l + 6 * ε) with hB
  have hB0 : 0 < B := mul_pos hc₃0 (Real.rpow_pos_of_pos hh _)
  have a4 : ((n + 2 : ℕ) : ℝ) * B ≤ c / 4 * U := by
    have j1 := hJ h hh h1 n hn1
    have j2 : ((n + 2 : ℕ) : ℝ) ≤ 2 * (CJ * h ^ (-ε)) := by
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have e : h ^ (-ε) * h ^ (3.492 - l + 6 * ε) = U := by
      rw [hU, ← Real.rpow_add hh]
      congr 1
      ring
    calc ((n + 2 : ℕ) : ℝ) * B ≤ 2 * (CJ * h ^ (-ε)) * B :=
          mul_le_mul_of_nonneg_right j2 hB0.le
      _ = 2 * CJ * c₃ * (h ^ (-ε) * h ^ (3.492 - l + 6 * ε)) := by rw [hB]; ring
      _ = c / 4 * U := by rw [e, hc₃]; field_simp; ring
  have hcU : 0 < c * U := mul_pos hc hU0
  obtain ⟨j, hj, a5⟩ := pf_pigeon (B := B) (v := c / 4 * U + c / 4 * U)
    (a1.trans (pf_split H hr0 hr16 hτ hn2))
    (by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add a2 a3)
    (by positivity) hB0.le (by nlinarith)
  set ρ : ℝ := (2 : ℝ) ^ j * r with hρ
  have hrρ : r ≤ ρ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
    nlinarith
  have hρ0 : 0 < ρ := lt_of_lt_of_le hr0 hrρ
  have hρ4 : ρ ≤ 4 * R := by
    have e1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ one_le_two (by omega)
    have e2 := mul_le_mul_of_nonneg_right e1 hr0.le
    have e3 : (2 : ℝ) ^ (n + 1) * r = 2 * ((2 : ℝ) ^ n * r) := by ring
    linarith
  refine ⟨ρ, hrρ, hρ4, ?_, ?_⟩
  · -- the bound for `h / ρ`
    have b1 := a5.trans (base b a C l c₁ ε η R h ρ τ X f G hR hτ hρ0 H)
    have hq : 0 < h / ρ := div_pos hh hρ0
    have hP : 0 < h ^ (b - ε) := Real.rpow_pos_of_pos hh _
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at b1
    have k := ab (M := C₆ / c₃) (p := 3.492 - l + 6 * ε)
      (q := 3.492 - l - b + 100 * ε + (b - ε) - 7 * ε) p6.le (by linarith) (by linarith)
    have e1 : h ^ (3.492 - l - b + 100 * ε + (b - ε) - 7 * ε) =
        h ^ (3.492 - l - b + 100 * ε) * h ^ (b - ε) / τ := by
      rw [hτd, Real.rpow_sub hh, Real.rpow_add hh _ (b - ε)]
    have k2 : C₆ * h ^ (3.492 - l - b + 100 * ε + (b - ε) - 7 * ε) ≤ B := by
      calc C₆ * h ^ (3.492 - l - b + 100 * ε + (b - ε) - 7 * ε)
          = c₃ * (C₆ / c₃ * h ^ (3.492 - l - b + 100 * ε + (b - ε) - 7 * ε)) := by field_simp
        _ ≤ B := mul_le_mul_of_nonneg_left k hc₃0.le
    have k3 := k2.trans b1
    rw [e1] at k3
    have e2 : C₆ * (h ^ (3.492 - l - b + 100 * ε) * h ^ (b - ε) / τ) =
        (C₆ * h ^ (b - ε) / τ) * h ^ (3.492 - l - b + 100 * ε) := by ring
    have e3 : C₆ * (h / (τ * ρ) * h ^ (b - ε)) = (C₆ * h ^ (b - ε) / τ) * (h / ρ) := by
      field_simp
    rw [e2, e3] at k3
    exact le_of_mul_le_mul_left k3 (by positivity)
  · -- the new matrix
    have hτ' : h ^ (100 * ε) ≤ τ := Real.rpow_le_rpow_of_exponent_ge hh h1.le (by linarith)
    have b1 := a5.trans (new b a C l c₁ ε η R h ρ τ (h ^ (100 * ε)) X f G hρ0 hτ' H)
    set q : ℝ := 2 * 3.492 - C - 3 * ε - 2 * η with hqd
    have hQ : 0 < C₇ * h ^ q := mul_pos hC₇ (Real.rpow_pos_of_pos hh _)
    have k := ab (M := C₇ / c₃) (p := 3.492 - l + 6 * ε) (q := q + (C - 3.492 - l + 100 * ε))
      p7.le (by linarith) (by rw [hqd]; linarith)
    have k2 : C₇ * h ^ q * h ^ (C - 3.492 - l + 100 * ε) ≤ B := by
      calc C₇ * h ^ q * h ^ (C - 3.492 - l + 100 * ε)
          = c₃ * (C₇ / c₃ * h ^ (q + (C - 3.492 - l + 100 * ε))) := by
            rw [Real.rpow_add hh q]; field_simp
        _ ≤ B := mul_le_mul_of_nonneg_left k hc₃0.le
    have k3 := (ENNReal.ofReal_le_ofReal k2).trans b1
    rw [ENNReal.ofReal_mul hQ.le] at k3
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hQ).ne' ENNReal.ofReal_ne_top).1 k3

end KPlane
