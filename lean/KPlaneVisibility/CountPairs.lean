-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.OneScaleDefs

/-!
# Aligned pairs with two common directions (8.9)

Cauchy--Schwarz over the cells of the quotient, and the localization of the distance near `h`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {l m : ℕ}

/-- Pairs `(x, y)` of centers whose difference is within `R' h²` of the line in `V_A` over `(1, w)`,
at a distance close to `h`, and two directions that are good at both points. -/
noncomputable def pairSum (l m : ℕ) (R' η h : ℝ) (X : Finset (Z (l + 1) m))
    (f : Z (l + 1) m → Mat (l + 1) m → ℝ) (D : Z (l + 1) m → Set (Mat (l + 1) m × E l)) : ℝ≥0∞ :=
  ∑ x ∈ X, ∑ y ∈ X, ∫⁻ A : Mat (l + 1) m, ∫⁻ w in wbox l, ∫⁻ w' in wbox l,
    {q : Mat (l + 1) m × E l × E l | ‖quot q.2.1 (slope q.1 q.2.1) (y - x)‖ ≤ R' * h ^ 2 ∧
      h ^ (1 + η) ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ h ^ (1 - η) ∧ h ^ η ≤ ‖q.2.1 - q.2.2‖ ∧
      (q.1, q.2.1) ∈ D x ∧ (q.1, q.2.2) ∈ D x ∧ (q.1, q.2.1) ∈ D y ∧ (q.1, q.2.2) ∈ D y}.indicator
      (fun q ↦ ENNReal.ofReal (f x q.1 * f y q.1)) (A, w, w')

/-! ## Finite combinatorics -/

private theorem cp_zero_le (a : ℝ≥0∞) : 0 ≤ a := by simp

private theorem cp_abs_add (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  simpa only [Real.norm_eq_abs] using norm_add_le a b

private theorem cp_abs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [Real.norm_eq_abs] using norm_sub_le a b

private theorem cp_net {α V : Type*} [DecidableEq α] [SeminormedAddCommGroup V] (q : α → V)
    (δ : ℝ) (hδ : 0 ≤ δ) (s : Finset α) :
    ∃ T : Finset α, T ⊆ s ∧ (∀ a ∈ T, ∀ b ∈ T, a ≠ b → δ < ‖q a - q b‖) ∧
      ∀ x ∈ s, ∃ t ∈ T, ‖q x - q t‖ ≤ δ := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, fun a ha => absurd ha (Finset.notMem_empty a),
      fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert x s _ ih =>
    obtain ⟨T, hT, hs, hc⟩ := ih
    by_cases hx : ∃ t ∈ T, ‖q x - q t‖ ≤ δ
    · refine ⟨T, hT.trans (Finset.subset_insert _ _), hs, ?_⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with h | h
      · rw [h]; exact hx
      · exact hc y h
    · have hx' : ∀ t ∈ T, δ < ‖q x - q t‖ := fun t ht =>
        lt_of_not_ge fun h => hx ⟨t, ht, h⟩
      refine ⟨insert x T, Finset.insert_subset_insert _ hT, ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with h | h <;> rcases Finset.mem_insert.1 hb with h' | h'
        · exact absurd (h.trans h'.symm) hab
        · rw [h]; exact hx' b h'
        · rw [h', norm_sub_rev]; exact hx' a h
        · exact hs a h b h' hab
      · intro y hy
        rcases Finset.mem_insert.1 hy with h | h
        · refine ⟨x, Finset.mem_insert_self _ _, ?_⟩
          rw [h, sub_self, norm_zero]; exact hδ
        · obtain ⟨t, ht, h2⟩ := hc y h
          exact ⟨t, Finset.mem_insert_of_mem ht, h2⟩

/-- Cauchy--Schwarz over cells. -/
private theorem cp_cells {α V : Type*} [DecidableEq α] [SeminormedAddCommGroup V]
    (X X' : Finset α) (q : α → V) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (a ρ : ℝ)
    (ha0 : 0 ≤ a) (hρ : 0 ≤ ρ) (hm : ∑ x ∈ X, f x ≤ 1)
    (ha : ∀ x ∈ X', a ≤ ∑ y ∈ X with ‖q y - q x‖ ≤ ρ, f y) :
    a * (∑ x ∈ X', f x) ^ 2 ≤
      ∑ x ∈ X', ∑ y ∈ X', if ‖q y - q x‖ ≤ 4 * ρ then f x * f y else 0 := by
  obtain ⟨T, hTX, hsep, hcov⟩ := cp_net q (2 * ρ) (by linarith) X'
  have hτ' : ∀ x, ∃ t, x ∈ X' → t ∈ T ∧ ‖q x - q t‖ ≤ 2 * ρ := by
    intro x
    by_cases hx : x ∈ X'
    · obtain ⟨t, ht, h⟩ := hcov x hx
      exact ⟨t, fun _ => ⟨ht, h⟩⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose τ hτ using hτ'
  have hcard : (T.card : ℝ) * a ≤ 1 := by
    have hdisj : Set.PairwiseDisjoint (↑T : Set α)
        (fun t => X.filter (fun y => ‖q y - q t‖ ≤ ρ)) := by
      intro t ht t' ht' hne
      refine Finset.disjoint_left.2 ?_
      intro y hy hy'
      have h1 := (Finset.mem_filter.1 hy).2
      have h2 := (Finset.mem_filter.1 hy').2
      have h3 := hsep t ht t' ht' hne
      have h4 : q t - q t' = (q y - q t') - (q y - q t) := by abel
      have h5 := norm_sub_le (q y - q t') (q y - q t)
      rw [← h4] at h5
      linarith
    calc (T.card : ℝ) * a = ∑ _t ∈ T, a := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ T, ∑ y ∈ X.filter (fun y => ‖q y - q t‖ ≤ ρ), f y :=
          Finset.sum_le_sum fun t ht => ha t (hTX ht)
      _ = ∑ y ∈ T.biUnion (fun t => X.filter (fun y => ‖q y - q t‖ ≤ ρ)), f y :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ y ∈ X, f y := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf y)
          intro y hy
          obtain ⟨t, _, h⟩ := Finset.mem_biUnion.1 hy
          exact (Finset.mem_filter.1 h).1
      _ ≤ 1 := hm
  have hmaps : ∀ x ∈ X', τ x ∈ T := fun x hx => (hτ x hx).1
  have hS : ∑ x ∈ X', f x = ∑ t ∈ T, ∑ x ∈ X' with τ x = t, f x :=
    (Finset.sum_fiberwise_of_maps_to hmaps f).symm
  have hcs : (∑ x ∈ X', f x) ^ 2 ≤ (T.card : ℝ) * ∑ t ∈ T, (∑ x ∈ X' with τ x = t, f x) ^ 2 := by
    rw [hS]; exact sq_sum_le_card_mul_sum_sq
  have hG : ∑ t ∈ T, (∑ x ∈ X' with τ x = t, f x) ^ 2 ≤
      ∑ x ∈ X', ∑ y ∈ X', if ‖q y - q x‖ ≤ 4 * ρ then f x * f y else 0 := by
    have e1 : ∀ t ∈ T, (∑ x ∈ X' with τ x = t, f x) ^ 2 =
        ∑ x ∈ X' with τ x = t, f x * ∑ y ∈ X' with τ y = τ x, f y := by
      intro t _
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2]
    rw [Finset.sum_congr rfl e1, Finset.sum_fiberwise_of_maps_to hmaps
      (fun x => f x * ∑ y ∈ X' with τ y = τ x, f y)]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun y hy => ?_
    by_cases hxy : τ y = τ x
    · have h1 := (hτ x hx).2
      have h2 := (hτ y hy).2
      rw [hxy] at h2
      have h4 : q y - q x = (q y - q (τ x)) - (q x - q (τ x)) := by abel
      have h5 := norm_sub_le (q y - q (τ x)) (q x - q (τ x))
      rw [← h4] at h5
      have h6 : ‖q y - q x‖ ≤ 4 * ρ := by linarith
      exact le_of_eq (by rw [if_pos hxy, if_pos h6])
    · rw [if_neg hxy]
      split_ifs
      · exact mul_nonneg (hf x) (hf y)
      · exact le_refl _
  have hG0 : 0 ≤ ∑ t ∈ T, (∑ x ∈ X' with τ x = t, f x) ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  calc a * (∑ x ∈ X', f x) ^ 2
      ≤ a * ((T.card : ℝ) * ∑ t ∈ T, (∑ x ∈ X' with τ x = t, f x) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs ha0
    _ = ((T.card : ℝ) * a) * ∑ t ∈ T, (∑ x ∈ X' with τ x = t, f x) ^ 2 := by ring
    _ ≤ 1 * ∑ t ∈ T, (∑ x ∈ X' with τ x = t, f x) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard hG0
    _ ≤ _ := by rw [one_mul]; exact hG

/-- A family in a ball of radius `C r` whose `r`-balls have mass at most `b` has mass `≤ N b`. -/
private theorem cp_cover {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (C : ℝ) : ∃ N : ℕ, ∀ (s : Finset α) (q : α → V) (f : α → ℝ) (b r : ℝ), 0 < r →
      (∀ a ∈ s, ‖q a‖ ≤ C * r) → (∀ a, 0 ≤ f a) → 0 ≤ b →
      (∀ a ∈ s, ∑ a' ∈ s with ‖q a' - q a‖ ≤ r, f a' ≤ b) → ∑ a ∈ s, f a ≤ N * b := by
  classical
  obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : V) C).totallyBounded (1 / 2) (by norm_num)
  refine ⟨htf.toFinset.card, ?_⟩
  intro s q f b r hr hq hf hb hball
  have hσ' : ∀ a, ∃ c, a ∈ s → c ∈ t ∧ dist (r⁻¹ • q a) c < 1 / 2 := by
    intro a
    by_cases ha : a ∈ s
    · have h1 : r⁻¹ • q a ∈ Metric.closedBall (0 : V) C := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),
          inv_mul_le_iff₀ hr, mul_comm r C]
        exact hq a ha
      obtain ⟨c, hc, h2⟩ := Set.mem_iUnion₂.1 (ht h1)
      exact ⟨c, fun _ => ⟨hc, h2⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose σ hσ using hσ'
  have hmaps : ∀ a ∈ s, σ a ∈ htf.toFinset := fun a ha => htf.mem_toFinset.2 (hσ a ha).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  calc ∑ c ∈ htf.toFinset, ∑ a ∈ s with σ a = c, f a ≤ ∑ _c ∈ htf.toFinset, b := by
        refine Finset.sum_le_sum fun c _ => ?_
        rcases (s.filter (fun a => σ a = c)).eq_empty_or_nonempty with h | ⟨a, ha⟩
        · rw [h, Finset.sum_empty]; exact hb
        · obtain ⟨has, hac⟩ := Finset.mem_filter.1 ha
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf y))
            (hball a has)
          intro a' ha'
          obtain ⟨has', hac'⟩ := Finset.mem_filter.1 ha'
          refine Finset.mem_filter.2 ⟨has', ?_⟩
          have h1 := (hσ a has).2
          have h2 := (hσ a' has').2
          rw [hac] at h1
          rw [hac'] at h2
          have h3 := dist_triangle_right (r⁻¹ • q a') (r⁻¹ • q a) c
          have h4 : dist (r⁻¹ • q a') (r⁻¹ • q a) = r⁻¹ * ‖q a' - q a‖ := by
            rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
          have h5 : r⁻¹ * ‖q a' - q a‖ ≤ 1 := by rw [← h4]; linarith
          rw [inv_mul_le_iff₀ hr, mul_one] at h5
          exact h5
    _ = (htf.toFinset.card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Geometry of the quotient -/

private theorem cp_apply {n : ℕ} (v : E n) (i : Fin n) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i

private theorem cp_norm_le {n : ℕ} (v : E n) (c : ℝ) (h : ∀ i, |v i| ≤ c) : ‖v‖ ≤ n * c := by
  have h0 : ‖v‖ ≤ ∑ i, |v i| := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
    simpa only [Real.norm_eq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |v i|)
        fun i _ => abs_nonneg _
  calc ‖v‖ ≤ ∑ i, |v i| := h0
    _ ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => h i
    _ = n * c := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem cp_quot_fst (w : E l) (v : E m) (z : Z (l + 1) m) (i : Fin l) :
    (quot w v z).1 i = z.1 i.succ - z.1 0 * w i := rfl

private theorem cp_quot_snd (w : E l) (v : E m) (z : Z (l + 1) m) :
    (quot w v z).2 = z.2 - z.1 0 • v := rfl

private theorem cp_quot_sub (w : E l) (v : E m) (y x : Z (l + 1) m) :
    quot w v (y - x) = quot w v y - quot w v x := by
  refine Prod.ext ?_ ?_
  · ext i
    show (y.1 i.succ - x.1 i.succ) - (y.1 0 - x.1 0) * w i =
      (y.1 i.succ - y.1 0 * w i) - (x.1 i.succ - x.1 0 * w i)
    ring
  · ext i
    show (y.2 i - x.2 i) - (y.1 0 - x.1 0) * v i =
      (y.2 i - y.1 0 * v i) - (x.2 i - x.1 0 * v i)
    ring

private theorem cp_slope_le {A : Mat (l + 1) m} (hA : A ∈ box (l + 1) m 1) {w : E l}
    (hw : w ∈ wbox l) (i : Fin m) : |slope A w i| ≤ (l : ℝ) + 1 := by
  have hA' : ∀ i j, |A i j| ≤ 1 := hA
  have hw' : ∀ i, |w i| ≤ 1 := hw
  have e : slope A w i = A i 0 + ∑ j : Fin l, A i j.succ * w j := rfl
  rw [e]
  have h1 : |∑ j : Fin l, A i j.succ * w j| ≤ (l : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin l, |A i j.succ * w j| ≤ ∑ _j : Fin l, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_one₀ (hA' i j.succ) (abs_nonneg _) (hw' j)
      _ = (l : ℝ) := by simp
  have h2 := cp_abs_add (A i 0) (∑ j : Fin l, A i j.succ * w j)
  have h3 := hA' i 0
  linarith

/-- A vector is controlled by its first coordinate and its image in the quotient. -/
private theorem cp_norm_quot {A : Mat (l + 1) m} (hA : A ∈ box (l + 1) m 1) {w : E l}
    (hw : w ∈ wbox l) (z : Z (l + 1) m) :
    ‖z‖ ≤ ((l : ℝ) + 1) * (m + 1) * (|z.1 0| + ‖quot w (slope A w) z‖) := by
  have hw' : ∀ i, |w i| ≤ 1 := hw
  have hq1 : ∀ i, |(quot w (slope A w) z).1 i| ≤ ‖quot w (slope A w) z‖ := fun i =>
    (cp_apply _ i).trans (norm_fst_le _)
  have hq2 : ‖(quot w (slope A w) z).2‖ ≤ ‖quot w (slope A w) z‖ := norm_snd_le _
  set ρ := ‖quot w (slope A w) z‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have ha0 : 0 ≤ |z.1 0| := abs_nonneg _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have h1 : ∀ i, |z.1 i| ≤ |z.1 0| + ρ := by
      intro i
      induction i using Fin.cases with
      | zero => linarith
      | succ j =>
        have h2 := hq1 j
        rw [cp_quot_fst] at h2
        have h3 : z.1 j.succ = (z.1 j.succ - z.1 0 * w j) + z.1 0 * w j := by ring
        have h4 := cp_abs_add (z.1 j.succ - z.1 0 * w j) (z.1 0 * w j)
        rw [← h3, abs_mul] at h4
        have h5 : |z.1 0| * |w j| ≤ |z.1 0| * 1 := mul_le_mul_of_nonneg_left (hw' j) ha0
        linarith
    have h2 := cp_norm_le z.1 _ h1
    push_cast at h2
    have h3 : 0 ≤ ((l : ℝ) + 1) * m * (|z.1 0| + ρ) := by positivity
    nlinarith
  · have h1 : ‖slope A w‖ ≤ (m : ℝ) * ((l : ℝ) + 1) := cp_norm_le _ _ (cp_slope_le hA hw)
    have h2 : z.2 = (quot w (slope A w) z).2 + z.1 0 • slope A w := by
      rw [cp_quot_snd, sub_add_cancel]
    have h3 : ‖z.2‖ ≤ ρ + |z.1 0| * ((m : ℝ) * ((l : ℝ) + 1)) := by
      calc ‖z.2‖ = ‖(quot w (slope A w) z).2 + z.1 0 • slope A w‖ := by rw [← h2]
        _ ≤ ‖(quot w (slope A w) z).2‖ + ‖z.1 0 • slope A w‖ := norm_add_le _ _
        _ ≤ ρ + |z.1 0| * ((m : ℝ) * ((l : ℝ) + 1)) := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add hq2 (mul_le_mul_of_nonneg_left h1 ha0)
    have h4 : 0 ≤ (l : ℝ) * |z.1 0| := by positivity
    have h5 : 0 ≤ ((l : ℝ) * m + l + m) * ρ := by positivity
    nlinarith

/-- The projection along `V_A` is controlled by the quotient. -/
private theorem cp_PA {A : Mat (l + 1) m} (hA : A ∈ box (l + 1) m 1) (w : E l)
    (z : Z (l + 1) m) : ‖PA A z‖ ≤ (m : ℝ) * (((l : ℝ) + 1) * ‖quot w (slope A w) z‖) := by
  have hA' : ∀ i j, |A i j| ≤ 1 := hA
  refine cp_norm_le _ _ fun i => ?_
  have e1 : (PA A z) i = z.2 i - ∑ j, A i j * z.1 j := by
    first
      | rfl
      | simp [PA, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      | simp [PA, Matrix.mulVec, dotProduct]
  have e2 : (quot w (slope A w) z).2 i =
      z.2 i - z.1 0 * (A i 0 + ∑ j : Fin l, A i j.succ * w j) := rfl
  have e : (PA A z) i = (quot w (slope A w) z).2 i -
      ∑ j : Fin l, A i j.succ * (quot w (slope A w) z).1 j := by
    have e3 : ∑ j : Fin l, A i j.succ * (quot w (slope A w) z).1 j =
        ∑ j : Fin l, A i j.succ * z.1 j.succ - z.1 0 * ∑ j : Fin l, A i j.succ * w j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cp_quot_fst]; ring
    rw [e1, e2, e3, Fin.sum_univ_succ]
    ring
  have h1 : |(quot w (slope A w) z).2 i| ≤ ‖quot w (slope A w) z‖ :=
    (cp_apply _ i).trans (norm_snd_le _)
  have h2 : |∑ j : Fin l, A i j.succ * (quot w (slope A w) z).1 j| ≤
      (l : ℝ) * ‖quot w (slope A w) z‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin l, |A i j.succ * (quot w (slope A w) z).1 j|
        ≤ ∑ _j : Fin l, ‖quot w (slope A w) z‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          calc |A i j.succ| * |(quot w (slope A w) z).1 j|
              ≤ 1 * ‖quot w (slope A w) z‖ :=
                mul_le_mul (hA' i j.succ) ((cp_apply _ j).trans (norm_fst_le _)) (abs_nonneg _)
                  zero_le_one
            _ = _ := one_mul _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e]
  have h3 := cp_abs_sub ((quot w (slope A w) z).2 i)
    (∑ j : Fin l, A i j.succ * (quot w (slope A w) z).1 j)
  linarith

private theorem cp_PA_sub (A : Mat (l + 1) m) (y' y x : Z (l + 1) m) :
    PA A (y' - x) - PA A (y - x) = PA A (y' - y) := by
  simp only [PA, Prod.fst_sub, Prod.snd_sub, map_sub]
  abel

/-! ## Volumes and measurability -/

private theorem cp_vol (a : ℝ) (ha : a ≠ 0) (b : Fin l → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume {w : E l | ∀ i, |b i - a * w i| ≤ ρ} ≤ ENNReal.ofReal ((2 * ρ / |a|) ^ l) := by
  have ha' : 0 < |a| := abs_pos.2 ha
  have hsub : {w : E l | ∀ i, |b i - a * w i| ≤ ρ} ⊆ (WithLp.ofLp : E l → Fin l → ℝ) ⁻¹'
      (Set.pi univ fun i => Icc (b i / a - ρ / |a|) (b i / a + ρ / |a|)) := by
    intro w hw i _
    have hi : |b i - a * w i| ≤ ρ := hw i
    have e : -((w i - b i / a) * a) = b i - a * w i := by
      rw [sub_mul, div_mul_cancel₀ _ ha]; ring
    have h : |w i - b i / a| ≤ ρ / |a| := by
      rw [le_div_iff₀ ha', ← abs_mul, ← abs_neg, e]; exact hi
    have h' := abs_le.1 h
    exact Set.mem_Icc.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩
  calc volume {w : E l | ∀ i, |b i - a * w i| ≤ ρ}
      ≤ volume ((WithLp.ofLp : E l → Fin l → ℝ) ⁻¹'
        (Set.pi univ fun i => Icc (b i / a - ρ / |a|) (b i / a + ρ / |a|))) := measure_mono hsub
    _ = volume (Set.pi univ fun i => Icc (b i / a - ρ / |a|) (b i / a + ρ / |a|)) :=
        (PiLp.volume_preserving_ofLp (Fin l)).measure_preimage
          (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet
    _ = ∏ _i : Fin l, ENNReal.ofReal (2 * ρ / |a|) := by
        rw [volume_pi_pi]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.volume_Icc]
        congr 1
        ring
    _ = ENNReal.ofReal ((2 * ρ / |a|) ^ l) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by positivity)]

private theorem cp_fin_w : volume (wbox l) < ∞ := by
  refine lt_of_le_of_lt (measure_mono ?_) (lt_of_le_of_lt
    (cp_vol (l := l) 1 one_ne_zero (fun _ => 0) 1 zero_le_one) ENNReal.ofReal_lt_top)
  intro w hw
  have hw' : ∀ i, |w i| ≤ 1 := hw
  show ∀ i, |(0 : ℝ) - 1 * w i| ≤ 1
  intro i
  rw [one_mul, zero_sub, abs_neg]
  exact hw' i

private theorem cp_fin_box (k m : ℕ) : (volume : Measure (Mat k m)) (box k m 1) < ∞ := by
  have hc : IsCompact (Set.pi univ fun _ : Fin m => Set.pi univ fun _ : Fin k => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have h := hc.measure_lt_top (μ := (volume : Measure (Fin m → Fin k → ℝ)))
  have h2 : (volume : Measure (Fin m → Fin k → ℝ)) (box k m 1) ≤
      (volume : Measure (Fin m → Fin k → ℝ))
        (Set.pi univ fun _ : Fin m => Set.pi univ fun _ : Fin k => Icc (-1 : ℝ) 1) := by
    refine measure_mono ?_
    intro A hA
    have hA' : ∀ i j, |A i j| ≤ 1 := hA
    intro i _ j _
    exact Set.mem_Icc.2 (abs_le.1 (hA' i j))
  exact lt_of_le_of_lt h2 h

private theorem cp_meas_box (k m : ℕ) : MeasurableSet (box k m 1) := by
  have e : box k m 1 = ⋂ i, ⋂ j, {A : Mat k m | ‖A i j‖ ≤ 1} := by
    ext A
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  exact measurableSet_le (Measurable.norm (Measurable.eval_matrix measurable_id)) measurable_const

private theorem cp_meas_slope :
    Measurable fun q : Mat (l + 1) m × E l => slope q.1 q.2 := by
  have h2 : Measurable fun q : Mat (l + 1) m × E l =>
      (fun i : Fin m => q.1 i 0 + ∑ j : Fin l, q.1 i j.succ * q.2 j) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Measurable.fun_add (Measurable.eval_matrix measurable_fst)
      (Finset.measurable_fun_sum _ fun j _ =>
        Measurable.fun_mul (Measurable.eval_matrix measurable_fst) ?_)
    exact (measurable_pi_apply j).comp
      ((WithLp.measurable_ofLp (p := 2) (X := Fin l → ℝ)).comp measurable_snd)
  exact (WithLp.measurable_toLp (p := 2) (X := Fin m → ℝ)).comp h2

private theorem cp_meas_quot (z : Z (l + 1) m) (c : ℝ) :
    MeasurableSet {q : Mat (l + 1) m × E l | ‖quot q.2 (slope q.1 q.2) z‖ ≤ c} := by
  have h : Measurable fun q : Mat (l + 1) m × E l => ((q.2, slope q.1 q.2), z) :=
    (measurable_snd.prodMk cp_meas_slope).prodMk measurable_const
  exact measurableSet_le (measurable_quot.comp h).norm measurable_const
/-! ## The two pointwise bounds -/

/-- Centers near `x` along one line: there are at most `C ρ / h²` of them. -/
private theorem cp_near (l m : ℕ) (R : ℝ) (hR : 1 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε h : ℝ) (X : Finset (Z (l + 1) m)) (f : Z (l + 1) m → Mat (l + 1) m → ℝ)
      (S : Z (l + 1) m → E l → Finset (E m)) (G : Z (l + 1) m → Set (Mat (l + 1) m × E l)),
      OneScale l m R ε h X f S G → ∀ x ∈ X, ∀ A ∈ box (l + 1) m 1, ∀ w ∈ wbox l,
      ∀ ρ : ℝ, 0 ≤ ρ →
      (∑ y ∈ X with (‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2 ∧ ‖y - x‖ ≤ ρ), f y A) ≤
        C * (ρ / h ^ 2 + 1) * h ^ (2 * (m : ℝ) + (l + 1) - ε) := by
  classical
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ((l : ℝ) + 1) * (m + 1) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hKdef]; nlinarith [mul_nonneg hl0 hm0]
  have hK0 : 0 < K := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨N, hN⟩ := cp_cover (α := Z (l + 1) m) (V := ℝ × Z l m) (16 * K * R * R)
  refine ⟨2 * N, by positivity, ?_⟩
  intro ε h X f S G H x hx A hA w hw ρ hρ
  have hh := H.h_pos
  have hr : 0 < h ^ 2 := by positivity
  have hr' : 0 < h ^ 2 / (4 * K * R) := by positivity
  have hCr : 16 * K * R * R * (h ^ 2 / (4 * K * R)) = 4 * R * h ^ 2 := by
    rw [← mul_div_assoc, div_eq_iff (by positivity)]; ring
  have hb : 0 ≤ h ^ (2 * (m : ℝ) + (l + 1) - ε) := Real.rpow_nonneg hh.le _
  set s := X.filter (fun y => ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2 ∧ ‖y - x‖ ≤ ρ) with hs
  have hj : ∀ y ∈ s, ⌊(y - x).1 0 / h ^ 2⌋ ∈ Finset.Icc ⌊-(ρ / h ^ 2)⌋ ⌊ρ / h ^ 2⌋ := by
    intro y hy
    have h1 := (Finset.mem_filter.1 hy).2.2
    have h2 : |(y - x).1 0| ≤ ρ := ((cp_apply _ 0).trans (norm_fst_le _)).trans h1
    have h3 := abs_le.1 h2
    refine Finset.mem_Icc.2 ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
    · rw [← neg_div]; exact div_le_div_of_nonneg_right h3.1 hr.le
    · exact div_le_div_of_nonneg_right h3.2 hr.le
  show ∑ y ∈ s, f y A ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hj (fun y => f y A)]
  have hfib : ∀ i ∈ Finset.Icc ⌊-(ρ / h ^ 2)⌋ ⌊ρ / h ^ 2⌋,
      ∑ y ∈ s with ⌊(y - x).1 0 / h ^ 2⌋ = i, f y A ≤
        N * h ^ (2 * (m : ℝ) + (l + 1) - ε) := by
    intro i _
    refine hN (s.filter (fun y => ⌊(y - x).1 0 / h ^ 2⌋ = i))
      (fun y => ((y - x).1 0 - i * h ^ 2, quot w (slope A w) (y - x))) (fun y => f y A)
      _ (h ^ 2 / (4 * K * R)) hr' ?_ (fun y => H.nonneg y A) hb ?_
    · intro y hy
      obtain ⟨hys, hyi⟩ := Finset.mem_filter.1 hy
      have h1 := (Finset.mem_filter.1 hys).2.1
      rw [hCr]
      refine norm_prod_le_iff.2 ⟨?_, h1⟩
      show ‖(y - x).1 0 - i * h ^ 2‖ ≤ 4 * R * h ^ 2
      have h2 := Int.floor_le ((y - x).1 0 / h ^ 2)
      have h3 := Int.lt_floor_add_one ((y - x).1 0 / h ^ 2)
      rw [hyi] at h2 h3
      rw [le_div_iff₀ hr] at h2
      rw [div_lt_iff₀ hr] at h3
      have h5 : h ^ 2 ≤ 4 * R * h ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hR hr.le, mul_pos hR0 hr]
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    · intro y hy
      have hyX : y ∈ X := (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).1
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := {y}) ?_
        (fun y' _ _ => H.nonneg y' A)) ?_
      · intro y' hy'
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy'
        have hy'X : y' ∈ X := (Finset.mem_filter.1 (Finset.mem_filter.1 hy1).1).1
        rw [Finset.mem_singleton]
        by_contra hne
        have hsep := H.separated y' hy'X y hyX hne
        have hp := norm_prod_le_iff.1 hy2
        have h1 : |(y' - y).1 0| ≤ h ^ 2 / (4 * K * R) := by
          have h2 : ‖((y' - x).1 0 - i * h ^ 2) - ((y - x).1 0 - i * h ^ 2)‖ ≤
            h ^ 2 / (4 * K * R) := hp.1
          have e : ((y' - x).1 0 - i * h ^ 2) - ((y - x).1 0 - i * h ^ 2) = (y' - y).1 0 := by
            show ((y'.1 0 - x.1 0) - i * h ^ 2) - ((y.1 0 - x.1 0) - i * h ^ 2) = y'.1 0 - y.1 0
            ring
          rw [e, Real.norm_eq_abs] at h2
          exact h2
        have h3 : ‖quot w (slope A w) (y' - y)‖ ≤ h ^ 2 / (4 * K * R) := by
          have h2 : ‖quot w (slope A w) (y' - x) - quot w (slope A w) (y - x)‖ ≤
            h ^ 2 / (4 * K * R) := hp.2
          rw [← cp_quot_sub, sub_sub_sub_cancel_right] at h2
          exact h2
        have h4 := cp_norm_quot hA hw (y' - y)
        rw [← hKdef] at h4
        have h5 : K * (|(y' - y).1 0| + ‖quot w (slope A w) (y' - y)‖) ≤
            K * (h ^ 2 / (4 * K * R) + h ^ 2 / (4 * K * R)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h3) hK0.le
        have h6 : K * (h ^ 2 / (4 * K * R) + h ^ 2 / (4 * K * R)) = R⁻¹ * h ^ 2 / 2 := by
          have e1 : R⁻¹ * R = 1 := inv_mul_cancel₀ hR0.ne'
          have e2 : K * (h ^ 2 / (4 * K * R)) = R⁻¹ * h ^ 2 / 4 := by
            rw [← mul_div_assoc, div_eq_iff (by positivity)]
            linear_combination (-(K * h ^ 2)) * e1
          rw [mul_add, e2]; ring
        have h7 : 0 < R⁻¹ * h ^ 2 := by positivity
        linarith
      · rw [Finset.sum_singleton]; exact H.cube_le y hyX A
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hρr : 0 ≤ ρ / h ^ 2 := by positivity
  have hcard : ((Finset.Icc ⌊-(ρ / h ^ 2)⌋ ⌊ρ / h ^ 2⌋).card : ℝ) ≤ 2 * (ρ / h ^ 2 + 1) := by
    have h0 : ⌊-(ρ / h ^ 2)⌋ ≤ ⌊ρ / h ^ 2⌋ := Int.floor_mono (by linarith)
    have h1 := Int.card_Icc_of_le ⌊-(ρ / h ^ 2)⌋ ⌊ρ / h ^ 2⌋ (by linarith)
    have h2 : ((Finset.Icc ⌊-(ρ / h ^ 2)⌋ ⌊ρ / h ^ 2⌋).card : ℝ) =
        (⌊ρ / h ^ 2⌋ : ℝ) + 1 - (⌊-(ρ / h ^ 2)⌋ : ℝ) := by exact_mod_cast h1
    have h3 := Int.floor_le (ρ / h ^ 2)
    have h4 := Int.lt_floor_add_one (-(ρ / h ^ 2))
    rw [h2]; linarith
  calc ((Finset.Icc ⌊-(ρ / h ^ 2)⌋ ⌊ρ / h ^ 2⌋).card : ℝ) *
        (N * h ^ (2 * (m : ℝ) + (l + 1) - ε))
      ≤ 2 * (ρ / h ^ 2 + 1) * (N * h ^ (2 * (m : ℝ) + (l + 1) - ε)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-- Centers far from `x`: few directions, and the mass of a tube around `x + V_A`. -/
private theorem cp_far (l m : ℕ) (R : ℝ) (hR : 1 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε h : ℝ) (X : Finset (Z (l + 1) m)) (f : Z (l + 1) m → Mat (l + 1) m → ℝ)
      (S : Z (l + 1) m → E l → Finset (E m)) (G : Z (l + 1) m → Set (Mat (l + 1) m × E l)),
      OneScale l m R ε h X f S G → ∀ x ∈ X, ∀ A ∈ box (l + 1) m 1,
      ∀ ρ : ℝ, 0 < ρ → 8 * (((l : ℝ) + 1) * (m + 1)) * R * h ^ 2 ≤ ρ →
      (∑ y ∈ X with ρ ≤ ‖y - x‖, ENNReal.ofReal (f y A) *
        (volume.restrict (wbox l)) {w | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2}) ≤
        ENNReal.ofReal (C * (h ^ 2 / ρ) ^ l * h ^ (2 * (m : ℝ) - ε)) := by
  classical
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ((l : ℝ) + 1) * (m + 1) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hKdef]; positivity
  have hR0 : 0 < R := by linarith
  obtain ⟨N, hN⟩ := cp_cover (α := Z (l + 1) m) (V := E m) (4 * m * ((l : ℝ) + 1))
  refine ⟨N * (16 * K * R) ^ l, by positivity, ?_⟩
  intro ε h X f S G H x hx A hA ρ hρ hρK
  rw [← hKdef] at hρK
  have hh := H.h_pos
  have hr : 0 < h ^ 2 := by positivity
  have hRr : 0 < R * h ^ 2 := by positivity
  have hb : 0 ≤ h ^ (2 * (m : ℝ) - ε) := Real.rpow_nonneg hh.le _
  have hB : 0 ≤ (16 * K * R * (h ^ 2 / ρ)) ^ l := by positivity
  have hterm : ∀ y ∈ X.filter (fun y => ρ ≤ ‖y - x‖), ENNReal.ofReal (f y A) *
      (volume.restrict (wbox l)) {w | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2} ≤
      if ‖PA A (y - x)‖ ≤ 4 * m * ((l : ℝ) + 1) * (R * h ^ 2) then
        ENNReal.ofReal (f y A) * ENNReal.ofReal ((16 * K * R * (h ^ 2 / ρ)) ^ l) else 0 := by
    intro y hy
    have hyρ := (Finset.mem_filter.1 hy).2
    have hSm : MeasurableSet {w : E l | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2} :=
      measurable_prodMk_left (x := A) (cp_meas_quot (y - x) (4 * R * h ^ 2))
    rw [Measure.restrict_apply hSm]
    rcases ({w : E l | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2} ∩
      wbox l).eq_empty_or_nonempty with he | ⟨w₀, hw₀, hw₀b⟩
    · rw [he, measure_empty, mul_zero]; exact cp_zero_le _
    · have hq : ‖quot w₀ (slope A w₀) (y - x)‖ ≤ 4 * R * h ^ 2 := hw₀
      have hcond : ‖PA A (y - x)‖ ≤ 4 * m * ((l : ℝ) + 1) * (R * h ^ 2) := by
        refine (cp_PA hA w₀ (y - x)).trans ?_
        have h1 : (m : ℝ) * (((l : ℝ) + 1) * ‖quot w₀ (slope A w₀) (y - x)‖) ≤
            (m : ℝ) * (((l : ℝ) + 1) * (4 * R * h ^ 2)) := by gcongr
        refine h1.trans (le_of_eq ?_)
        ring
      rw [if_pos hcond]
      refine mul_le_mul_right ?_ _
      have h1 := cp_norm_quot hA hw₀b (y - x)
      rw [← hKdef] at h1
      have h2 : K * (|(y - x).1 0| + ‖quot w₀ (slope A w₀) (y - x)‖) ≤
          K * (|(y - x).1 0| + 4 * R * h ^ 2) := by gcongr
      have h3 : ρ ≤ 2 * K * |(y - x).1 0| := by nlinarith
      have hΔ : 0 < |(y - x).1 0| := by
        by_contra hcon
        have h4 : |(y - x).1 0| = 0 := le_antisymm (not_lt.1 hcon) (abs_nonneg _)
        rw [h4, mul_zero] at h3
        linarith
      have hsub : {w : E l | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2} ∩ wbox l ⊆
          {w : E l | ∀ i, |(fun i : Fin l => (y - x).1 i.succ) i - (y - x).1 0 * w i| ≤
            4 * R * h ^ 2} := by
        intro w hw
        have hw1 : ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2 := hw.1
        show ∀ i, |(y - x).1 i.succ - (y - x).1 0 * w i| ≤ 4 * R * h ^ 2
        intro i
        have h5 := (cp_apply (quot w (slope A w) (y - x)).1 i).trans (norm_fst_le _)
        rw [cp_quot_fst] at h5
        exact h5.trans hw1
      refine (measure_mono hsub).trans ((cp_vol _ (abs_pos.1 hΔ) _ _ (by positivity)).trans ?_)
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ l)
      rw [div_le_iff₀ hΔ]
      have e : 16 * K * R * (h ^ 2 / ρ) * |(y - x).1 0| =
          8 * R * h ^ 2 * (2 * K * |(y - x).1 0| / ρ) := by ring
      have h6 : 1 ≤ 2 * K * |(y - x).1 0| / ρ := (one_le_div₀ hρ).2 h3
      have h7 : 8 * R * h ^ 2 * 1 ≤ 8 * R * h ^ 2 * (2 * K * |(y - x).1 0| / ρ) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      rw [e]; linarith
  have htube : ∑ y ∈ X with ‖PA A (y - x)‖ ≤ 4 * m * ((l : ℝ) + 1) * (R * h ^ 2), f y A ≤
      N * h ^ (2 * (m : ℝ) - ε) := by
    refine hN (X.filter (fun y => ‖PA A (y - x)‖ ≤ 4 * m * ((l : ℝ) + 1) * (R * h ^ 2)))
      (fun y => PA A (y - x)) (fun y => f y A) _ (R * h ^ 2) hRr
      (fun y hy => (Finset.mem_filter.1 hy).2) (fun y => H.nonneg y A) hb ?_
    intro y hy
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y' _ _ => H.nonneg y' A))
      (H.base_le y (Finset.mem_filter.1 hy).1 A)
    intro y' hy'
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy'
    refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy1).1, ?_⟩
    have h2 : ‖PA A (y' - x) - PA A (y - x)‖ ≤ R * h ^ 2 := hy2
    rw [cp_PA_sub] at h2
    exact h2
  calc _ ≤ ∑ y ∈ X with ρ ≤ ‖y - x‖,
        (if ‖PA A (y - x)‖ ≤ 4 * m * ((l : ℝ) + 1) * (R * h ^ 2) then
        ENNReal.ofReal (f y A) * ENNReal.ofReal ((16 * K * R * (h ^ 2 / ρ)) ^ l) else 0) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ y ∈ X, (if ‖PA A (y - x)‖ ≤ 4 * m * ((l : ℝ) + 1) * (R * h ^ 2) then
        ENNReal.ofReal (f y A) * ENNReal.ofReal ((16 * K * R * (h ^ 2 / ρ)) ^ l) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => cp_zero_le _)
    _ = (∑ y ∈ X with ‖PA A (y - x)‖ ≤ 4 * m * ((l : ℝ) + 1) * (R * h ^ 2),
          ENNReal.ofReal (f y A)) * ENNReal.ofReal ((16 * K * R * (h ^ 2 / ρ)) ^ l) := by
        rw [← Finset.sum_filter, Finset.sum_mul]
    _ = ENNReal.ofReal ((∑ y ∈ X with ‖PA A (y - x)‖ ≤ 4 * m * ((l : ℝ) + 1) * (R * h ^ 2),
          f y A) * (16 * K * R * (h ^ 2 / ρ)) ^ l) := by
        rw [ENNReal.ofReal_mul' hB, ENNReal.ofReal_sum_of_nonneg fun y _ => H.nonneg y A]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_right htube hB).trans (le_of_eq ?_)
        rw [mul_pow (16 * K * R) (h ^ 2 / ρ) l]
        ring

/-! ## Integration over the matrix and the two directions -/

/-- The product measure behind the iterated integrals of `pairSum`. -/
private noncomputable def cpM (l m : ℕ) : Measure (Mat (l + 1) m × E l × E l) :=
  (volume : Measure (Mat (l + 1) m)).prod
    (((volume : Measure (E l)).restrict (wbox l)).prod ((volume : Measure (E l)).restrict (wbox l)))

private theorem cp_tri (φ : Mat (l + 1) m × E l × E l → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ A : Mat (l + 1) m, ∫⁻ w in wbox l, ∫⁻ w' in wbox l, φ (A, w, w') =
      ∫⁻ q, φ q ∂(cpM l m) := by
  unfold cpM
  rw [lintegral_prod _ hφ.aemeasurable]
  refine lintegral_congr fun A => ?_
  have h2 : Measurable fun z : E l × E l => φ (A, z) := hφ.comp measurable_prodMk_left
  exact (lintegral_prod (fun z : E l × E l => φ (A, z)) h2.aemeasurable).symm

private theorem cp_sum_le {α Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset α)
    (f : α → Ω → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ q, f i q ∂μ ≤ ∫⁻ q, ∑ i ∈ s, f i q ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- Cauchy--Schwarz for the integral, in the linearized form `t g ≤ g² + t²`. -/
private theorem cp_square {α Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Finset α)
    (φ : α → Ω → ℝ≥0∞) (H : Ω → ℝ≥0∞) (a t : ℝ≥0∞) (B : Set Ω) (hB : MeasurableSet B)
    (h : ∀ q, a * (∑ x ∈ X, φ x q) ^ 2 ≤ H q) (hs : ∀ q, q ∉ B → ∀ x ∈ X, φ x q = 0) :
    a * t * ∑ x ∈ X, ∫⁻ q, φ x q ∂μ ≤ ∫⁻ q, H q ∂μ + a * t ^ 2 * μ B := by
  calc a * t * ∑ x ∈ X, ∫⁻ q, φ x q ∂μ ≤ a * t * ∫⁻ q, ∑ x ∈ X, φ x q ∂μ :=
        mul_le_mul_right (cp_sum_le μ X φ) _
    _ ≤ ∫⁻ q, a * t * ∑ x ∈ X, φ x q ∂μ := lintegral_const_mul_le _ _
    _ ≤ ∫⁻ q, (H q + B.indicator (fun _ => a * t ^ 2) q) ∂μ := by
        refine lintegral_mono fun q => ?_
        show a * t * ∑ x ∈ X, φ x q ≤ H q + B.indicator (fun _ => a * t ^ 2) q
        by_cases hq : q ∈ B
        · rw [Set.indicator_of_mem hq]
          rcases le_total (∑ x ∈ X, φ x q) t with hle | hle
          · calc a * t * ∑ x ∈ X, φ x q ≤ a * t * t := mul_le_mul_right hle _
              _ = a * t ^ 2 := by ring
              _ ≤ _ := le_add_self
          · calc a * t * ∑ x ∈ X, φ x q
                ≤ a * (∑ x ∈ X, φ x q) * ∑ x ∈ X, φ x q :=
                  mul_le_mul_left (mul_le_mul_right hle _) _
              _ = a * (∑ x ∈ X, φ x q) ^ 2 := by ring
              _ ≤ H q := h q
              _ ≤ _ := le_self_add
        · rw [Finset.sum_eq_zero (hs q hq), mul_zero]; exact cp_zero_le _
    _ = ∫⁻ q, H q ∂μ + a * t ^ 2 * μ B := by
        rw [lintegral_add_right _ (measurable_const.indicator hB), lintegral_indicator_const hB]

/-- Two good directions at `x` that are not too close. -/
private def cpP (κ : ℝ) (Dx : Set (Mat (l + 1) m × E l)) : Set (Mat (l + 1) m × E l × E l) :=
  {q | (q.1, q.2.1) ∈ Dx ∧ (q.1, q.2.2) ∈ Dx ∧ κ ≤ ‖q.2.1 - q.2.2‖}

/-- The direction `w` is aligned with `z`. -/
private def cpQ (c : ℝ) (z : Z (l + 1) m) : Set (Mat (l + 1) m × E l × E l) :=
  {q | ‖quot q.2.1 (slope q.1 q.2.1) z‖ ≤ c}

private theorem cp_meas_P (κ : ℝ) {Dx : Set (Mat (l + 1) m × E l)} (hD : MeasurableSet Dx) :
    MeasurableSet (cpP κ Dx) := by
  have h1 : Measurable fun q : Mat (l + 1) m × E l × E l => (q.1, q.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h2 : Measurable fun q : Mat (l + 1) m × E l × E l => (q.1, q.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have h3 : Measurable fun q : Mat (l + 1) m × E l × E l => ‖q.2.1 - q.2.2‖ :=
    ((measurable_fst.comp measurable_snd).fun_sub (measurable_snd.comp measurable_snd)).norm
  exact (h1 hD).inter ((h2 hD).inter (measurableSet_le measurable_const h3))

private theorem cp_meas_Q (c : ℝ) (z : Z (l + 1) m) : MeasurableSet (cpQ (l := l) c z) := by
  have h1 : Measurable fun q : Mat (l + 1) m × E l × E l => (q.1, q.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact h1 (cp_meas_quot z c)

/-- Two directions: the slices of `Dx` are so large that most `w'` are far from `w`. -/
private theorem cp_two (κ θ : ℝ) (hκ : 0 ≤ κ) (hκθ : (2 * κ) ^ l ≤ θ / 2) (hθ : 0 ≤ θ)
    (Dx : Set (Mat (l + 1) m × E l)) (hD : MeasurableSet Dx) (hDw : ∀ q ∈ Dx, q.2 ∈ wbox l)
    (hDθ : ∀ A w, (A, w) ∈ Dx → ENNReal.ofReal θ ≤ volume {w' | (A, w') ∈ Dx})
    (F : Mat (l + 1) m → ℝ≥0∞) (hF : Measurable F) :
    ENNReal.ofReal (θ / 2) * ∫⁻ A, F A * volume {w | (A, w) ∈ Dx} ≤
      ∫⁻ q, (cpP κ Dx).indicator (fun q => F q.1) q ∂(cpM l m) := by
  have hFm : Measurable fun q : Mat (l + 1) m × E l × E l => F q.1 := hF.comp measurable_fst
  rw [← cp_tri _ (hFm.indicator (cp_meas_P κ hD))]
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun A => ?_)
  show ENNReal.ofReal (θ / 2) * (F A * volume {w | (A, w) ∈ Dx}) ≤
    ∫⁻ w in wbox l, ∫⁻ w' in wbox l, (cpP κ Dx).indicator (fun q => F q.1) (A, w, w')
  have hSm : MeasurableSet {w | (A, w) ∈ Dx} := measurable_prodMk_left (x := A) hD
  have hSw : {w | (A, w) ∈ Dx} ⊆ wbox l := fun w hw => hDw (A, w) hw
  have e1 : ENNReal.ofReal (θ / 2) * (F A * volume {w | (A, w) ∈ Dx}) =
      ∫⁻ w in wbox l, {w | (A, w) ∈ Dx}.indicator (fun _ => ENNReal.ofReal (θ / 2) * F A) w := by
    rw [lintegral_indicator_const hSm, Measure.restrict_eq_self _ hSw, mul_assoc]
  rw [e1]
  refine lintegral_mono fun w => ?_
  show {w | (A, w) ∈ Dx}.indicator (fun _ => ENNReal.ofReal (θ / 2) * F A) w ≤
    ∫⁻ w' in wbox l, (cpP κ Dx).indicator (fun q => F q.1) (A, w, w')
  by_cases hw : (A, w) ∈ Dx
  · have hTm : MeasurableSet {w' : E l | (A, w') ∈ Dx ∧ κ ≤ ‖w - w'‖} :=
      hSm.inter (measurableSet_le measurable_const (measurable_const.fun_sub measurable_id).norm)
    have hTw : {w' : E l | (A, w') ∈ Dx ∧ κ ≤ ‖w - w'‖} ⊆ wbox l := fun w' h => hSw h.1
    have e2 : ∫⁻ w' in wbox l, (cpP κ Dx).indicator (fun q => F q.1) (A, w, w') =
        F A * volume {w' : E l | (A, w') ∈ Dx ∧ κ ≤ ‖w - w'‖} := by
      rw [← Measure.restrict_eq_self volume hTw, ← lintegral_indicator_const hTm]
      refine lintegral_congr fun w' => ?_
      by_cases h : (A, w') ∈ Dx ∧ κ ≤ ‖w - w'‖
      · have h' : (A, w, w') ∈ cpP κ Dx := ⟨hw, h.1, h.2⟩
        rw [Set.indicator_of_mem h', Set.indicator_of_mem (show w' ∈ {w' : E l |
          (A, w') ∈ Dx ∧ κ ≤ ‖w - w'‖} from h)]
      · have h' : (A, w, w') ∉ cpP κ Dx := fun hq => h ⟨hq.2.1, hq.2.2⟩
        rw [Set.indicator_of_notMem h', Set.indicator_of_notMem (show w' ∉ {w' : E l |
          (A, w') ∈ Dx ∧ κ ≤ ‖w - w'‖} from h)]
    rw [e2, Set.indicator_of_mem (show w ∈ {w | (A, w) ∈ Dx} from hw), mul_comm]
    refine mul_le_mul_right ?_ _
    have hcov : {w' | (A, w') ∈ Dx} ⊆ {w' : E l | (A, w') ∈ Dx ∧ κ ≤ ‖w - w'‖} ∪
        {w' : E l | ∀ i, |(fun i : Fin l => w i) i - 1 * w' i| ≤ κ} := by
      intro w' hw'
      by_cases h : κ ≤ ‖w - w'‖
      · exact Or.inl ⟨hw', h⟩
      · refine Or.inr ?_
        show ∀ i, |w i - 1 * w' i| ≤ κ
        intro i
        have h1 : |w i - w' i| ≤ ‖w - w'‖ := cp_apply (w - w') i
        rw [one_mul]
        exact h1.trans (not_le.1 h).le
    have h1 : ENNReal.ofReal θ ≤ volume {w' : E l | (A, w') ∈ Dx ∧ κ ≤ ‖w - w'‖} +
        ENNReal.ofReal (θ / 2) := by
      refine (hDθ A w hw).trans ((measure_mono hcov).trans ((measure_union_le _ _).trans ?_))
      refine add_le_add le_rfl ((cp_vol 1 one_ne_zero _ κ hκ).trans ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_one, div_one]; exact hκθ
    have h2 : ENNReal.ofReal θ = ENNReal.ofReal (θ / 2) + ENNReal.ofReal (θ / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
    rw [h2] at h1
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h1
  · rw [Set.indicator_of_notMem (show w ∉ {w | (A, w) ∈ Dx} from hw)]; exact cp_zero_le _
/-- The mass of the good triples survives the removal of thin slices. -/
private theorem cp_mass {R ε h : ℝ} {X : Finset (Z (l + 1) m)}
    {f : Z (l + 1) m → Mat (l + 1) m → ℝ} {S : Z (l + 1) m → E l → Finset (E m)}
    {G : Z (l + 1) m → Set (Mat (l + 1) m × E l)} (H : OneScale l m R ε h X f S G)
    (D : Z (l + 1) m → Set (Mat (l + 1) m × E l)) (θ Vb : ℝ) (hθ : 0 ≤ θ)
    (hVb : (volume : Measure (Mat (l + 1) m)) (box (l + 1) m 1) ≤ ENNReal.ofReal Vb)
    (hθV : θ * Vb ≤ h ^ ε / 2)
    (hslice : ∀ x ∈ X, ∀ A, volume {w | (A, w) ∈ G x} ≤
      volume {w | (A, w) ∈ D x} + ENNReal.ofReal θ) :
    ENNReal.ofReal (h ^ ε / 2) ≤
      ∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ D x} := by
  have hFm : ∀ x, Measurable fun A => ENNReal.ofReal (f x A) := fun x =>
    ENNReal.measurable_ofReal.comp (H.meas x)
  have hmass : ∀ A, ∑ x ∈ X, ENNReal.ofReal (f x A) ≤ 1 := by
    intro A
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => H.nonneg x A]
    exact ENNReal.ofReal_le_one.2 (H.mass A)
  have h1 : ∀ x ∈ X, ENNReal.ofReal (∫ q in G x, f x q.1 ∂((volume : Measure (Mat (l + 1) m)).prod
      ((volume : Measure (E l)).restrict (wbox l)))) ≤
      ∫⁻ A, ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ G x} := by
    intro x hx
    have hfm : Measurable fun q : Mat (l + 1) m × E l => f x q.1 := (H.meas x).comp measurable_fst
    have hint : ∫ q in G x, f x q.1 ∂((volume : Measure (Mat (l + 1) m)).prod
        ((volume : Measure (E l)).restrict (wbox l))) =
        (∫⁻ q in G x, ENNReal.ofReal (f x q.1) ∂((volume : Measure (Mat (l + 1) m)).prod
          ((volume : Measure (E l)).restrict (wbox l)))).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (f := fun q : Mat (l + 1) m × E l => f x q.1)
        (Filter.Eventually.of_forall fun q : Mat (l + 1) m × E l => H.nonneg x q.1)
        hfm.aestronglyMeasurable
    refine (le_of_eq (congrArg ENNReal.ofReal hint)).trans (ENNReal.ofReal_toReal_le.trans ?_)
    have hofm : Measurable fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1) :=
      ENNReal.measurable_ofReal.comp hfm
    rw [← lintegral_indicator (H.good_meas x hx), lintegral_prod _
      (hofm.indicator (H.good_meas x hx)).aemeasurable]
    refine lintegral_mono fun A => ?_
    show ∫⁻ w in wbox l, (G x).indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1))
      (A, w) ≤ ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ G x}
    have e : ∀ w, (G x).indicator (fun q : Mat (l + 1) m × E l => ENNReal.ofReal (f x q.1)) (A, w) =
        {w | (A, w) ∈ G x}.indicator (fun _ => ENNReal.ofReal (f x A)) w := by
      intro w
      by_cases hw : (A, w) ∈ G x
      · rw [Set.indicator_of_mem hw,
          Set.indicator_of_mem (show w ∈ {w | (A, w) ∈ G x} from hw)]
      · rw [Set.indicator_of_notMem hw,
          Set.indicator_of_notMem (show w ∉ {w | (A, w) ∈ G x} from hw)]
    refine (le_of_eq (lintegral_congr e)).trans ?_
    refine (lintegral_indicator_const_le _ _).trans (mul_le_mul_right ?_ _)
    exact Measure.restrict_apply_le _ _
  have h2 : ENNReal.ofReal (h ^ ε) ≤
      ∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ G x} := by
    refine (ENNReal.ofReal_le_ofReal H.good_mass).trans
      ((ENNReal.ofReal_sum_of_nonneg ?_).le.trans (Finset.sum_le_sum h1))
    exact fun x _ => integral_nonneg fun q => H.nonneg x q.1
  have h3 : ∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ G x} ≤
      (∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ D x}) +
        ENNReal.ofReal (h ^ ε / 2) := by
    calc ∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ G x}
        ≤ ∑ x ∈ X, ((∫⁻ A, ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ D x}) +
            (∫⁻ A, ENNReal.ofReal (f x A) * ENNReal.ofReal θ)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [← lintegral_add_right _ ((hFm x).mul_const _)]
          refine lintegral_mono fun A => ?_
          show ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ G x} ≤
            ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ D x} +
              ENNReal.ofReal (f x A) * ENNReal.ofReal θ
          rw [← mul_add]
          exact mul_le_mul_right (hslice x hx A) _
      _ = (∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ D x}) +
            (∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) * ENNReal.ofReal θ) := Finset.sum_add_distrib
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          refine (cp_sum_le _ _ _).trans ?_
          calc ∫⁻ A, ∑ x ∈ X, ENNReal.ofReal (f x A) * ENNReal.ofReal θ
              ≤ ∫⁻ A, (box (l + 1) m 1).indicator (fun _ => ENNReal.ofReal θ) A := by
                refine lintegral_mono fun A => ?_
                show ∑ x ∈ X, ENNReal.ofReal (f x A) * ENNReal.ofReal θ ≤
                  (box (l + 1) m 1).indicator (fun _ => ENNReal.ofReal θ) A
                by_cases hA : A ∈ box (l + 1) m 1
                · rw [Set.indicator_of_mem hA, ← Finset.sum_mul]
                  calc _ ≤ 1 * ENNReal.ofReal θ := mul_le_mul_left (hmass A) _
                    _ = _ := one_mul _
                · refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) (cp_zero_le _)
                  rw [H.chart x A hA, ENNReal.ofReal_zero, zero_mul]
            _ ≤ ENNReal.ofReal θ * volume (box (l + 1) m 1) := lintegral_indicator_const_le _ _
            _ ≤ ENNReal.ofReal θ * ENNReal.ofReal Vb := mul_le_mul_right hVb _
            _ = ENNReal.ofReal (θ * Vb) := (ENNReal.ofReal_mul hθ).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal hθV
  have h4 : ENNReal.ofReal (h ^ ε) = ENNReal.ofReal (h ^ ε / 2) + ENNReal.ofReal (h ^ ε / 2) := by
    have h5 : 0 ≤ h ^ ε := Real.rpow_nonneg H.h_pos.le _
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  rw [h4] at h2
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (h2.trans h3)

/-- The upper bound: all aligned pairs are in `pairSum`, near `x`, or far from `x`. -/
private theorem cp_upper {R ε h : ℝ} {X : Finset (Z (l + 1) m)}
    {f : Z (l + 1) m → Mat (l + 1) m → ℝ} {S : Z (l + 1) m → E l → Finset (E m)}
    {G : Z (l + 1) m → Set (Mat (l + 1) m × E l)} (H : OneScale l m R ε h X f S G)
    (D : Z (l + 1) m → Set (Mat (l + 1) m × E l)) (hD : ∀ x ∈ X, MeasurableSet (D x))
    (hDw : ∀ x ∈ X, ∀ q ∈ D x, q.2 ∈ wbox l) (η Vn Vf : ℝ) (Vb Vw : ℝ≥0∞)
    (hVb : (volume : Measure (Mat (l + 1) m)) (box (l + 1) m 1) ≤ Vb)
    (hVw : (volume : Measure (E l)) (wbox l) ≤ Vw)
    (hnear : ∀ x ∈ X, ∀ A ∈ box (l + 1) m 1, ∀ w ∈ wbox l,
      (∑ y ∈ X with (‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2 ∧ ‖y - x‖ ≤ h ^ (1 + η)),
        f y A) ≤ Vn)
    (hfar : ∀ x ∈ X, ∀ A ∈ box (l + 1) m 1,
      (∑ y ∈ X with h ^ (1 - η) ≤ ‖y - x‖, ENNReal.ofReal (f y A) *
        (volume.restrict (wbox l)) {w | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2}) ≤
        ENNReal.ofReal Vf) :
    ∫⁻ q, ∑ x ∈ X, ∑ y ∈ X, (cpQ (4 * R * h ^ 2) (y - x) ∩ (cpP (h ^ η) (D x) ∩
        cpP (h ^ η) (D y))).indicator (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q
        ∂(cpM l m) ≤
      pairSum l m (4 * R) η h X f D + ENNReal.ofReal Vn * (Vb * (Vw * Vw)) +
        ENNReal.ofReal Vf * (Vb * Vw) := by
  classical
  have hmass : ∀ A, ∑ x ∈ X, ENNReal.ofReal (f x A) ≤ 1 := by
    intro A
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => H.nonneg x A]
    exact ENNReal.ofReal_le_one.2 (H.mass A)
  have hgm : ∀ x y, Measurable fun q : Mat (l + 1) m × E l × E l =>
      ENNReal.ofReal (f x q.1 * f y q.1) := fun x y =>
    ENNReal.measurable_ofReal.comp
      (((H.meas x).comp measurable_fst).fun_mul ((H.meas y).comp measurable_fst))
  -- the set in `pairSum`
  obtain ⟨Rs, hRs⟩ : ∃ Rs : Z (l + 1) m → Z (l + 1) m → Set (Mat (l + 1) m × E l × E l),
      Rs = fun x y => {q : Mat (l + 1) m × E l × E l |
        ‖quot q.2.1 (slope q.1 q.2.1) (y - x)‖ ≤ 4 * R * h ^ 2 ∧
        h ^ (1 + η) ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ h ^ (1 - η) ∧ h ^ η ≤ ‖q.2.1 - q.2.2‖ ∧
        (q.1, q.2.1) ∈ D x ∧ (q.1, q.2.2) ∈ D x ∧ (q.1, q.2.1) ∈ D y ∧ (q.1, q.2.2) ∈ D y} :=
    ⟨_, rfl⟩
  have hRm : ∀ x ∈ X, ∀ y ∈ X, MeasurableSet (Rs x y) := by
    intro x hx y hy
    have e : Rs x y = (cpQ (4 * R * h ^ 2) (y - x) ∩ (cpP (h ^ η) (D x) ∩ cpP (h ^ η) (D y))) ∩
        {_q : Mat (l + 1) m × E l × E l | h ^ (1 + η) ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ h ^ (1 - η)} := by
      rw [hRs]
      ext q
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨⟨h1, ⟨h5, h6, h4⟩, ⟨h7, h8, h4⟩⟩, h2, h3⟩
      · rintro ⟨⟨h1, ⟨h5, h6, h4⟩, ⟨h7, h8, _⟩⟩, h2, h3⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [e]
    exact ((cp_meas_Q _ _).inter ((cp_meas_P _ (hD x hx)).inter (cp_meas_P _ (hD y hy)))).inter
      (MeasurableSet.const _)
  have hpair : pairSum l m (4 * R) η h X f D = ∑ x ∈ X, ∑ y ∈ X,
      ∫⁻ q, (Rs x y).indicator (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q ∂(cpM l m) := by
    have e : ∀ x ∈ X, ∀ y ∈ X, ∫⁻ A : Mat (l + 1) m, ∫⁻ w in wbox l, ∫⁻ w' in wbox l,
        (Rs x y).indicator (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) (A, w, w') =
        ∫⁻ q, (Rs x y).indicator (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q ∂(cpM l m) :=
      fun x hx y hy => cp_tri _ ((hgm x y).indicator (hRm x hx y hy))
    rw [hRs] at e ⊢
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => e x hx y hy
  obtain ⟨r, hr⟩ : ∃ r : Mat (l + 1) m × E l × E l → ℝ≥0∞, r = fun q => ∑ x ∈ X, ∑ y ∈ X,
      (Rs x y).indicator (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q := ⟨_, rfl⟩
  have hrm : Measurable r := by
    rw [hr]
    exact Finset.measurable_fun_sum _ fun x hx => Finset.measurable_fun_sum _ fun y hy =>
      (hgm x y).indicator (hRm x hx y hy)
  have hrint : ∫⁻ q, r q ∂(cpM l m) = pairSum l m (4 * R) η h X f D := by
    rw [hpair, hr]
    rw [lintegral_finsetSum X fun x hx => Finset.measurable_fun_sum _ fun y hy =>
      (hgm x y).indicator (hRm x hx y hy)]
    refine Finset.sum_congr rfl fun x hx => ?_
    exact lintegral_finsetSum X fun y hy => (hgm x y).indicator (hRm x hx y hy)
  -- the far pairs
  obtain ⟨u, hu⟩ : ∃ u : Mat (l + 1) m × E l × E l → ℝ≥0∞, u = fun q => ∑ x ∈ X,
      ∑ y ∈ X with h ^ (1 - η) ≤ ‖y - x‖, (cpQ (4 * R * h ^ 2) (y - x)).indicator
        (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q := ⟨_, rfl⟩
  have huint : ∫⁻ q, u q ∂(cpM l m) ≤ ENNReal.ofReal Vf * (Vb * Vw) := by
    rw [hu]
    rw [lintegral_finsetSum X fun x _ => Finset.measurable_fun_sum _ fun y _ =>
      (hgm x y).indicator (cp_meas_Q _ _)]
    have e1 : ∀ x ∈ X, ∫⁻ q, ∑ y ∈ X with h ^ (1 - η) ≤ ‖y - x‖,
        (cpQ (4 * R * h ^ 2) (y - x)).indicator
          (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q ∂(cpM l m) ≤
        ∫⁻ A, ∑ y ∈ X with h ^ (1 - η) ≤ ‖y - x‖, ENNReal.ofReal (f x A * f y A) * Vw *
          (volume.restrict (wbox l)) {w | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2} := by
      intro x _
      rw [lintegral_finsetSum _ fun y _ => (hgm x y).indicator (cp_meas_Q _ _)]
      refine le_trans (Finset.sum_le_sum fun y _ => ?_) (cp_sum_le _ _ _)
      rw [← cp_tri _ ((hgm x y).indicator (cp_meas_Q _ _))]
      refine lintegral_mono fun A => ?_
      have hle : ∀ w, ∫⁻ w' in wbox l, (cpQ (4 * R * h ^ 2) (y - x)).indicator
          (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) (A, w, w') ≤
          {w | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2}.indicator
            (fun _ => ENNReal.ofReal (f x A * f y A) * Vw) w := by
        intro w
        by_cases hw : ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2
        · rw [Set.indicator_of_mem (show w ∈ {w | ‖quot w (slope A w) (y - x)‖ ≤
            4 * R * h ^ 2} from hw)]
          have e2 : ∀ w', (cpQ (4 * R * h ^ 2) (y - x)).indicator
              (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) (A, w, w') =
              ENNReal.ofReal (f x A * f y A) := fun w' =>
            Set.indicator_of_mem (show (A, w, w') ∈ cpQ (4 * R * h ^ 2) (y - x) from hw) _
          rw [lintegral_congr e2, setLIntegral_const]
          exact mul_le_mul_right hVw _
        · have e2 : ∀ w', (cpQ (4 * R * h ^ 2) (y - x)).indicator
              (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) (A, w, w') = 0 := fun w' =>
            Set.indicator_of_notMem (show (A, w, w') ∉ cpQ (4 * R * h ^ 2) (y - x) from hw) _
          rw [lintegral_congr e2, lintegral_zero]
          exact cp_zero_le _
      exact (lintegral_mono hle).trans (lintegral_indicator_const_le _ _)
    refine (Finset.sum_le_sum e1).trans ((cp_sum_le _ _ _).trans ?_)
    calc ∫⁻ A, ∑ x ∈ X, ∑ y ∈ X with h ^ (1 - η) ≤ ‖y - x‖, ENNReal.ofReal (f x A * f y A) * Vw *
          (volume.restrict (wbox l)) {w | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2}
        ≤ ∫⁻ A, (box (l + 1) m 1).indicator (fun _ => Vw * ENNReal.ofReal Vf) A := by
          refine lintegral_mono fun A => ?_
          show ∑ x ∈ X, ∑ y ∈ X with h ^ (1 - η) ≤ ‖y - x‖, ENNReal.ofReal (f x A * f y A) * Vw *
            (volume.restrict (wbox l)) {w | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2} ≤
            (box (l + 1) m 1).indicator (fun _ => Vw * ENNReal.ofReal Vf) A
          by_cases hA : A ∈ box (l + 1) m 1
          · rw [Set.indicator_of_mem hA]
            calc _ ≤ ∑ x ∈ X, ENNReal.ofReal (f x A) * (Vw * ENNReal.ofReal Vf) := by
                  refine Finset.sum_le_sum fun x hx => ?_
                  have e3 : ∑ y ∈ X with h ^ (1 - η) ≤ ‖y - x‖,
                      ENNReal.ofReal (f x A * f y A) * Vw * (volume.restrict (wbox l))
                        {w | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2} =
                      ENNReal.ofReal (f x A) * (Vw * ∑ y ∈ X with h ^ (1 - η) ≤ ‖y - x‖,
                        ENNReal.ofReal (f y A) * (volume.restrict (wbox l))
                        {w | ‖quot w (slope A w) (y - x)‖ ≤ 4 * R * h ^ 2}) := by
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun y _ => ?_
                    rw [ENNReal.ofReal_mul (H.nonneg x A)]
                    ring
                  rw [e3]
                  exact mul_le_mul_right (mul_le_mul_right (hfar x hx A hA) _) _
              _ = (∑ x ∈ X, ENNReal.ofReal (f x A)) * (Vw * ENNReal.ofReal Vf) :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ 1 * (Vw * ENNReal.ofReal Vf) := mul_le_mul_left (hmass A) _
              _ = _ := one_mul _
          · refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_))
              (cp_zero_le _)
            rw [H.chart x A hA, zero_mul, ENNReal.ofReal_zero, zero_mul, zero_mul]
      _ ≤ Vw * ENNReal.ofReal Vf * volume (box (l + 1) m 1) := lintegral_indicator_const_le _ _
      _ ≤ Vw * ENNReal.ofReal Vf * Vb := mul_le_mul_right hVb _
      _ = ENNReal.ofReal Vf * (Vb * Vw) := by ring
  -- the near pairs
  have hBm : MeasurableSet ((box (l + 1) m 1) ×ˢ (univ : Set (E l × E l))) :=
    (cp_meas_box (l + 1) m).prod MeasurableSet.univ
  have hBv : cpM l m ((box (l + 1) m 1) ×ˢ (univ : Set (E l × E l))) ≤ Vb * (Vw * Vw) := by
    unfold cpM
    rw [Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    exact mul_le_mul' hVb (mul_le_mul' hVw hVw)
  have hpt : ∀ q : Mat (l + 1) m × E l × E l, ∑ x ∈ X, ∑ y ∈ X,
      (cpQ (4 * R * h ^ 2) (y - x) ∩ (cpP (h ^ η) (D x) ∩
        cpP (h ^ η) (D y))).indicator (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q ≤
      r q + ((box (l + 1) m 1) ×ˢ (univ : Set (E l × E l))).indicator
        (fun _ => ENNReal.ofReal Vn) q + u q := by
    intro q
    by_cases hq : q.1 ∈ box (l + 1) m 1 ∧ q.2.1 ∈ wbox l
    · have hqB : q ∈ (box (l + 1) m 1) ×ˢ (univ : Set (E l × E l)) := ⟨hq.1, Set.mem_univ _⟩
      rw [Set.indicator_of_mem hqB, hr, hu]
      have hxn : ∀ x ∈ X, ∑ y ∈ X, (cpQ (4 * R * h ^ 2) (y - x) ∩ (cpP (h ^ η) (D x) ∩
          cpP (h ^ η) (D y))).indicator (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q ≤
          ∑ y ∈ X, (Rs x y).indicator (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q +
          ENNReal.ofReal (f x q.1) * ENNReal.ofReal Vn +
          ∑ y ∈ X with h ^ (1 - η) ≤ ‖y - x‖, (cpQ (4 * R * h ^ 2) (y - x)).indicator
            (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q := by
        intro x hx
        have hn : ∑ y ∈ X, (if ‖quot q.2.1 (slope q.1 q.2.1) (y - x)‖ ≤ 4 * R * h ^ 2 ∧
            ‖y - x‖ ≤ h ^ (1 + η) then ENNReal.ofReal (f x q.1 * f y q.1) else 0) ≤
            ENNReal.ofReal (f x q.1) * ENNReal.ofReal Vn := by
          rw [← Finset.sum_filter]
          calc _ = ENNReal.ofReal (f x q.1) * ENNReal.ofReal
                (∑ y ∈ X with (‖quot q.2.1 (slope q.1 q.2.1) (y - x)‖ ≤ 4 * R * h ^ 2 ∧
                  ‖y - x‖ ≤ h ^ (1 + η)), f y q.1) := by
                rw [ENNReal.ofReal_sum_of_nonneg fun y _ => H.nonneg y q.1, Finset.mul_sum]
                exact Finset.sum_congr rfl fun y _ => ENNReal.ofReal_mul (H.nonneg x q.1)
            _ ≤ _ := mul_le_mul_right
                (ENNReal.ofReal_le_ofReal (hnear x hx q.1 hq.1 q.2.1 hq.2)) _
        refine le_trans ?_ (add_le_add (add_le_add le_rfl hn) le_rfl)
        rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hH : q ∈ cpQ (4 * R * h ^ 2) (y - x) ∩ (cpP (h ^ η) (D x) ∩ cpP (h ^ η) (D y))
        · rw [Set.indicator_of_mem hH]
          have hQ : q ∈ cpQ (4 * R * h ^ 2) (y - x) := hH.1
          have hPx : q ∈ cpP (h ^ η) (D x) := hH.2.1
          have hPy : q ∈ cpP (h ^ η) (D y) := hH.2.2
          by_cases h1 : ‖y - x‖ ≤ h ^ (1 + η)
          · have hc : ‖quot q.2.1 (slope q.1 q.2.1) (y - x)‖ ≤ 4 * R * h ^ 2 ∧
              ‖y - x‖ ≤ h ^ (1 + η) := ⟨hQ, h1⟩
            rw [if_pos hc]
            exact le_trans le_add_self le_self_add
          · by_cases h2 : h ^ (1 - η) ≤ ‖y - x‖
            · rw [if_pos h2, Set.indicator_of_mem hQ]
              exact le_add_self
            · have hR : q ∈ Rs x y := by
                rw [hRs]
                exact ⟨hQ, (not_le.1 h1).le, (not_le.1 h2).le, hPx.2.2, hPx.1, hPx.2.1,
                  hPy.1, hPy.2.1⟩
              rw [Set.indicator_of_mem hR]
              exact le_trans le_self_add le_self_add
        · rw [Set.indicator_of_notMem hH]
          exact cp_zero_le _
      refine (Finset.sum_le_sum hxn).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      refine add_le_add (add_le_add le_rfl ?_) le_rfl
      rw [← Finset.sum_mul]
      calc _ ≤ 1 * ENNReal.ofReal Vn := mul_le_mul_left (hmass q.1) _
        _ = _ := one_mul _
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => ?_))
        (cp_zero_le _)
      by_cases hA : q.1 ∈ box (l + 1) m 1
      · refine Set.indicator_of_notMem (fun hH => hq ⟨hA, ?_⟩) _
        have hPx : q ∈ cpP (h ^ η) (D x) := hH.2.1
        exact hDw x hx (q.1, q.2.1) hPx.1
      · refine Set.indicator_apply_eq_zero.2 fun _ => ?_
        rw [H.chart x q.1 hA, zero_mul, ENNReal.ofReal_zero]
  refine (lintegral_mono hpt).trans ?_
  have hrB : Measurable fun q : Mat (l + 1) m × E l × E l =>
      r q + ((box (l + 1) m 1) ×ˢ (univ : Set (E l × E l))).indicator
        (fun _ => ENNReal.ofReal Vn) q := hrm.fun_add (measurable_const.indicator hBm)
  rw [lintegral_add_left hrB, lintegral_add_left hrm,
    lintegral_indicator_const hBm, hrint]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_right hBv _)) huint
/-! ## Arithmetic of the exponents -/

private theorem cp_pow_mul {h : ℝ} (hh : 0 < h) (a b c : ℝ) (e : a + b = c) :
    h ^ a * h ^ b = h ^ c := by rw [← Real.rpow_add hh, e]

private theorem cp_pow_le {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {a b : ℝ} (e : b ≤ a) :
    h ^ a ≤ h ^ b := Real.rpow_le_rpow_of_exponent_ge hh h1 e

private theorem cp_final {h s ε V K : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hε : 0 < ε) (hV : 0 < V)
    (hK : 0 ≤ K) (hs : h ^ ε * (64 * V * (1 + K)) ≤ 1) :
    h ^ (s + 12 * ε) + K * h ^ (s + 11 * ε) ≤ h ^ (s + 7 * ε) / (64 * V) := by
  have e1 : h ^ (s + 12 * ε) ≤ h ^ (s + 8 * ε) := cp_pow_le hh h1 (by linarith)
  have e2 : h ^ (s + 11 * ε) ≤ h ^ (s + 8 * ε) := cp_pow_le hh h1 (by linarith)
  have e3 : h ^ (s + 7 * ε) * h ^ ε = h ^ (s + 8 * ε) := cp_pow_mul hh _ _ _ (by ring)
  have p7 : 0 < h ^ (s + 7 * ε) := Real.rpow_pos_of_pos hh _
  have e4 : K * h ^ (s + 11 * ε) ≤ K * h ^ (s + 8 * ε) := mul_le_mul_of_nonneg_left e2 hK
  rw [le_div_iff₀ (by positivity)]
  calc (h ^ (s + 12 * ε) + K * h ^ (s + 11 * ε)) * (64 * V)
      ≤ (h ^ (s + 8 * ε) + K * h ^ (s + 8 * ε)) * (64 * V) :=
        mul_le_mul_of_nonneg_right (add_le_add e1 e4) (by positivity)
    _ = h ^ (s + 7 * ε) * (h ^ ε * (64 * V * (1 + K))) := by rw [← e3]; ring
    _ ≤ h ^ (s + 7 * ε) * 1 := mul_le_mul_of_nonneg_left hs p7.le
    _ = h ^ (s + 7 * ε) := mul_one _

private theorem cp_final_near {h s ε C e₁ : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hε1 : 12 * ε ≤ 1) (hC : 0 ≤ C) (he : e₁ = s + 1 - ε) :
    C * (h ^ (1 + 12 * ε) / h ^ 2 + 1) * h ^ e₁ ≤ 2 * C * h ^ (s + 11 * ε) := by
  have a1 : h ^ (1 + 12 * ε) / h ^ 2 = h ^ (12 * ε - 1) := by
    have h2 : (h ^ 2 : ℝ) = h ^ (2 : ℝ) := (Real.rpow_two h).symm
    rw [h2, ← Real.rpow_sub hh]
    congr 1; ring
  have a2 : 1 ≤ h ^ (12 * ε - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh h1 (by linarith)
  have a3 : h ^ (12 * ε - 1) * h ^ e₁ = h ^ (s + 11 * ε) :=
    cp_pow_mul hh _ _ _ (by rw [he]; ring)
  have p : 0 < h ^ e₁ := Real.rpow_pos_of_pos hh _
  rw [a1]
  calc C * (h ^ (12 * ε - 1) + 1) * h ^ e₁
      ≤ C * (h ^ (12 * ε - 1) + h ^ (12 * ε - 1)) * h ^ e₁ := by gcongr
    _ = 2 * C * (h ^ (12 * ε - 1) * h ^ e₁) := by ring
    _ = _ := by rw [a3]

private theorem cp_final_far {h ε C : ℝ} {l : ℕ} {M : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hε : 0 < ε) (hl : 1 ≤ l) (hC : 0 ≤ C) :
    C * (h ^ 2 / h ^ (1 - 12 * ε)) ^ l * h ^ (M - ε) ≤ C * h ^ ((l : ℝ) + M + 11 * ε) := by
  have a1 : h ^ 2 / h ^ (1 - 12 * ε) = h ^ (1 + 12 * ε) := by
    have h2 : (h ^ 2 : ℝ) = h ^ (2 : ℝ) := (Real.rpow_two h).symm
    rw [h2, ← Real.rpow_sub hh]
    congr 1; ring
  have a2 : (h ^ (1 + 12 * ε)) ^ l = h ^ ((1 + 12 * ε) * l) :=
    (Real.rpow_mul_natCast hh.le _ l).symm
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [a1, a2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [cp_pow_mul hh _ _ _ rfl]
  refine cp_pow_le hh h1 ?_
  nlinarith [mul_nonneg hε.le (sub_nonneg.2 hl')]

/-- (8.9): many aligned pairs at distance about `h`, with all losses at most `c ε`. -/
theorem count_pairs (hl : 2 ≤ l) (hm : 1 ≤ m) : ∃ c : ℝ, 1 ≤ c ∧ ∀ ε : ℝ, 0 < ε → c * ε ≤ 1 / 100 →
    ∀ R : ℝ, 1 ≤ R → ∃ R' h₀ : ℝ, 1 ≤ R' ∧ 0 < h₀ ∧
      ∀ (h : ℝ) (X : Finset (Z (l + 1) m)) (f : Z (l + 1) m → Mat (l + 1) m → ℝ)
        (S : Z (l + 1) m → E l → Finset (E m)) (G : Z (l + 1) m → Set (Mat (l + 1) m × E l)),
        h < h₀ → OneScale l m R ε h X f S G →
        ∃ D : Z (l + 1) m → Set (Mat (l + 1) m × E l), (∀ x ∈ X, D x ⊆ G x ∧ MeasurableSet (D x)) ∧
          (∀ x ∈ X, ∀ A w, (A, w) ∈ D x → ENNReal.ofReal (h ^ (c * ε)) ≤ volume {w' | (A, w') ∈ D x}) ∧
          ENNReal.ofReal (h ^ ((l : ℝ) + 2 * m + c * ε)) ≤ pairSum l m R' (c * ε) h X f D := by
  classical
  refine ⟨12, by norm_num, ?_⟩
  intro ε hε hcε R hR
  have hR0 : 0 < R := by linarith
  obtain ⟨Cn, hCn, hnear⟩ := cp_near l m R hR
  obtain ⟨Cf, hCf, hfar⟩ := cp_far l m R hR
  obtain ⟨Vb, hVb1, hVb⟩ : ∃ Vb : ℝ, 1 ≤ Vb ∧
      (volume : Measure (Mat (l + 1) m)) (box (l + 1) m 1) ≤ ENNReal.ofReal Vb :=
    ⟨((volume : Measure (Mat (l + 1) m)) (box (l + 1) m 1)).toReal + 1,
      by linarith [ENNReal.toReal_nonneg (a := (volume : Measure (Mat (l + 1) m))
        (box (l + 1) m 1))],
      (ENNReal.ofReal_toReal (cp_fin_box (l + 1) m).ne).symm.le.trans
        (ENNReal.ofReal_le_ofReal (by linarith))⟩
  obtain ⟨Vw, hVw1, hVw⟩ : ∃ Vw : ℝ, 1 ≤ Vw ∧
      (volume : Measure (E l)) (wbox l) ≤ ENNReal.ofReal Vw :=
    ⟨((volume : Measure (E l)) (wbox l)).toReal + 1,
      by linarith [ENNReal.toReal_nonneg (a := (volume : Measure (E l)) (wbox l))],
      (ENNReal.ofReal_toReal (cp_fin_w (l := l)).ne).symm.le.trans
        (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have hVb0 : 0 < Vb := by linarith
  have hVw0 : 0 < Vw := by linarith
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = Vb * (Vw * Vw) := ⟨_, rfl⟩
  have hV0 : 0 < V := by rw [hVdef]; positivity
  have hVV : Vb * Vw ≤ V := by
    rw [hVdef]
    refine mul_le_mul_of_nonneg_left ?_ hVb0.le
    nlinarith
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : ℝ, K₁ = (2 * Cn + Cf) * V := ⟨_, rfl⟩
  have hK₁ : 0 ≤ K₁ := by rw [hK₁def]; positivity
  obtain ⟨K₂, hK₂def⟩ : ∃ K₂ : ℝ, K₂ = 8 * (((l : ℝ) + 1) * (m + 1)) * R := ⟨_, rfl⟩
  have hK₂ : 0 ≤ K₂ := by rw [hK₂def]; positivity
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = K₂ + 4 + 2 * Vb + 64 * V * (1 + K₁) := ⟨_, rfl⟩
  have hW1 : 0 ≤ 64 * V * (1 + K₁) := by positivity
  have hW0 : 0 < W := by rw [hWdef]; linarith
  refine ⟨4 * R, (W⁻¹) ^ (1 / ε), by linarith, Real.rpow_pos_of_pos (inv_pos.2 hW0) _, ?_⟩
  intro h X f S G hlt H
  have hh := H.h_pos
  have h1 := H.h_lt.le
  have hu0 : 0 < h ^ ε := Real.rpow_pos_of_pos hh _
  have hu : h ^ ε * W ≤ 1 := by
    have h2 : h ^ ε ≤ ((W⁻¹) ^ (1 / ε)) ^ ε := Real.rpow_le_rpow hh.le hlt.le hε.le
    rw [← Real.rpow_mul (inv_pos.2 hW0).le, one_div_mul_cancel hε.ne', Real.rpow_one] at h2
    calc h ^ ε * W ≤ W⁻¹ * W := mul_le_mul_of_nonneg_right h2 hW0.le
      _ = 1 := inv_mul_cancel₀ hW0.ne'
  have hsmall : ∀ a : ℝ, a ≤ W → h ^ ε * a ≤ 1 := fun a ha =>
    (mul_le_mul_of_nonneg_left ha hu0.le).trans hu
  have hs1 : h ^ ε * K₂ ≤ 1 := hsmall _ (by rw [hWdef]; linarith)
  have hs2 : h ^ ε * 4 ≤ 1 := hsmall _ (by rw [hWdef]; linarith)
  have hs3 : h ^ ε * (2 * Vb) ≤ 1 := hsmall _ (by rw [hWdef]; linarith)
  have hs4 : h ^ ε * (64 * V * (1 + K₁)) ≤ 1 := hsmall _ (by rw [hWdef]; linarith)
  have hθ0 : 0 < h ^ (2 * ε) := Real.rpow_pos_of_pos hh _
  have hκ0 : 0 < h ^ (12 * ε) := Real.rpow_pos_of_pos hh _
  have hθu : h ^ (2 * ε) = h ^ ε * h ^ ε := (cp_pow_mul hh _ _ _ (by ring)).symm
  -- the set `D`
  obtain ⟨D, hDdef⟩ : ∃ D : Z (l + 1) m → Set (Mat (l + 1) m × E l), D = fun x =>
      {p | p ∈ G x ∧ ENNReal.ofReal (h ^ (2 * ε)) ≤ volume {w' | (p.1, w') ∈ G x}} := ⟨_, rfl⟩
  have hmemD : ∀ x A w, (A, w) ∈ D x ↔ ((A, w) ∈ G x ∧
      ENNReal.ofReal (h ^ (2 * ε)) ≤ volume {w' | (A, w') ∈ G x}) := by
    intro x A w; rw [hDdef]; exact Iff.rfl
  have hDG : ∀ x, D x ⊆ G x := by
    rintro x ⟨A, w⟩ hp; exact ((hmemD x A w).1 hp).1
  have hDm : ∀ x ∈ X, MeasurableSet (D x) := by
    intro x hx
    rw [hDdef]
    have h2 : Measurable fun p : Mat (l + 1) m × E l =>
        (volume : Measure (E l)) (Prod.mk p.1 ⁻¹' (G x)) :=
      (measurable_measure_prodMk_left (H.good_meas x hx)).comp measurable_fst
    exact (H.good_meas x hx).inter (measurableSet_le measurable_const h2)
  have hDθ : ∀ x ∈ X, ∀ A w, (A, w) ∈ D x →
      ENNReal.ofReal (h ^ (2 * ε)) ≤ volume {w' | (A, w') ∈ D x} := by
    intro x _ A w hAw
    have h2 := ((hmemD x A w).1 hAw).2
    exact h2.trans (measure_mono fun w' hw' => (hmemD x A w').2 ⟨hw', h2⟩)
  have hDw : ∀ x ∈ X, ∀ q ∈ D x, q.2 ∈ wbox l := fun x hx q hq =>
    (H.good_dir x hx q (hDG x hq)).1
  refine ⟨D, fun x hx => ⟨hDG x, hDm x hx⟩, ?_, ?_⟩
  · intro x hx A w hAw
    exact (ENNReal.ofReal_le_ofReal (cp_pow_le hh h1 (by linarith))).trans (hDθ x hx A w hAw)
  -- the mass of `D`
  have hmassD : ENNReal.ofReal (h ^ ε / 2) ≤
      ∑ x ∈ X, ∫⁻ A, ENNReal.ofReal (f x A) * volume {w | (A, w) ∈ D x} := by
    refine cp_mass H D (h ^ (2 * ε)) Vb hθ0.le hVb ?_ ?_
    · rw [hθu]; nlinarith [mul_le_mul_of_nonneg_left hs3 hu0.le]
    · intro x _ A
      by_cases h2 : ENNReal.ofReal (h ^ (2 * ε)) ≤ volume {w' | (A, w') ∈ G x}
      · exact (measure_mono fun w hw => (hmemD x A w).2 ⟨hw, h2⟩).trans le_self_add
      · exact (not_le.1 h2).le.trans le_add_self
  -- two directions
  have hκθ : (2 * h ^ (12 * ε)) ^ l ≤ h ^ (2 * ε) / 2 := by
    have h2 : h ^ (12 * ε) ≤ h ^ (3 * ε) := cp_pow_le hh h1 (by linarith)
    have h3 : h ^ (3 * ε) = h ^ (2 * ε) * h ^ ε := (cp_pow_mul hh _ _ _ (by ring)).symm
    have h4 : 2 * h ^ (12 * ε) ≤ h ^ (2 * ε) / 2 := by
      rw [h3] at h2; nlinarith [mul_le_mul_of_nonneg_left hs2 hθ0.le]
    have h5 : h ^ (2 * ε) ≤ 1 := Real.rpow_le_one hh.le h1 (by linarith)
    have h6 : (2 * h ^ (12 * ε)) ^ l ≤ (2 * h ^ (12 * ε)) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
    rw [pow_one] at h6
    exact h6.trans h4
  have hFm : ∀ x, Measurable fun A => ENNReal.ofReal (f x A) := fun x =>
    ENNReal.measurable_ofReal.comp (H.meas x)
  have hQ : ENNReal.ofReal (h ^ (3 * ε) / 4) ≤ ∑ x ∈ X, ∫⁻ q, (cpP (h ^ (12 * ε)) (D x)).indicator
      (fun q => ENNReal.ofReal (f x q.1)) q ∂(cpM l m) := by
    have e : h ^ (3 * ε) / 4 = h ^ (2 * ε) / 2 * (h ^ ε / 2) := by
      have h3 : h ^ (3 * ε) = h ^ (2 * ε) * h ^ ε := (cp_pow_mul hh _ _ _ (by ring)).symm
      rw [h3]; ring
    rw [e, ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right hmassD _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => cp_two (h ^ (12 * ε)) (h ^ (2 * ε)) hκ0.le hκθ hθ0.le
      (D x) (hDm x hx) (hDw x hx) (hDθ x hx) (fun A => ENNReal.ofReal (f x A)) (hFm x)
  -- cells
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ≥0∞, T = ∫⁻ q, ∑ x ∈ X, ∑ y ∈ X, (cpQ (4 * R * h ^ 2) (y - x) ∩
        (cpP (h ^ (12 * ε)) (D x) ∩ cpP (h ^ (12 * ε)) (D y))).indicator
        (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q ∂(cpM l m) := ⟨_, rfl⟩
  have ha0 : 0 < h ^ ((l : ℝ) + 2 * m + ε) := Real.rpow_pos_of_pos hh _
  have hcell : ∀ q : Mat (l + 1) m × E l × E l,
      ENNReal.ofReal (h ^ ((l : ℝ) + 2 * m + ε)) * (∑ x ∈ X, (cpP (h ^ (12 * ε)) (D x)).indicator
        (fun q => ENNReal.ofReal (f x q.1)) q) ^ 2 ≤
      ∑ x ∈ X, ∑ y ∈ X, (cpQ (4 * R * h ^ 2) (y - x) ∩
        (cpP (h ^ (12 * ε)) (D x) ∩ cpP (h ^ (12 * ε)) (D y))).indicator
        (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q := by
    intro q
    have hc := cp_cells X (X.filter (fun x => q ∈ cpP (h ^ (12 * ε)) (D x)))
      (fun y => quot q.2.1 (slope q.1 q.2.1) y) (fun y => f y q.1) (fun y => H.nonneg y q.1)
      (h ^ ((l : ℝ) + 2 * m + ε)) (R * h ^ 2) ha0.le (by positivity) (H.mass q.1) (by
        intro x hx
        obtain ⟨hxX, hxP⟩ := Finset.mem_filter.1 hx
        have h2 := H.good_line x hxX (q.1, q.2.1) (hDG x hxP.1)
        refine h2.trans (le_of_eq (Finset.sum_congr (Finset.filter_congr fun y _ => ?_)
          fun _ _ => rfl))
        show ‖quot q.2.1 (slope q.1 q.2.1) (y - x)‖ ≤ R * h ^ 2 ↔
          ‖quot q.2.1 (slope q.1 q.2.1) y - quot q.2.1 (slope q.1 q.2.1) x‖ ≤ R * h ^ 2
        rw [cp_quot_sub])
    have e1 : ∑ x ∈ X, (cpP (h ^ (12 * ε)) (D x)).indicator
        (fun q => ENNReal.ofReal (f x q.1)) q =
        ENNReal.ofReal (∑ x ∈ X with q ∈ cpP (h ^ (12 * ε)) (D x), f x q.1) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ => H.nonneg x q.1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : q ∈ cpP (h ^ (12 * ε)) (D x)
      · rw [Set.indicator_of_mem hx, if_pos hx]
      · rw [Set.indicator_of_notMem hx, if_neg hx]
    have hS0 : 0 ≤ ∑ x ∈ X with q ∈ cpP (h ^ (12 * ε)) (D x), f x q.1 :=
      Finset.sum_nonneg fun x _ => H.nonneg x q.1
    rw [e1, ← ENNReal.ofReal_pow hS0, ← ENNReal.ofReal_mul ha0.le]
    refine (ENNReal.ofReal_le_ofReal hc).trans ?_
    have hn : ∀ x y : Z (l + 1) m, 0 ≤ (if ‖quot q.2.1 (slope q.1 q.2.1) y -
        quot q.2.1 (slope q.1 q.2.1) x‖ ≤ 4 * (R * h ^ 2) then f x q.1 * f y q.1 else 0) := by
      intro x y
      split_ifs
      · exact mul_nonneg (H.nonneg x q.1) (H.nonneg y q.1)
      · exact le_refl _
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => hn x y,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : q ∈ cpP (h ^ (12 * ε)) (D x)
    · rw [if_pos hx, ENNReal.ofReal_sum_of_nonneg fun y _ => hn x y, Finset.sum_filter]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : q ∈ cpP (h ^ (12 * ε)) (D y)
      · rw [if_pos hy]
        by_cases hq : ‖quot q.2.1 (slope q.1 q.2.1) y -
            quot q.2.1 (slope q.1 q.2.1) x‖ ≤ 4 * (R * h ^ 2)
        · rw [if_pos hq]
          have hq' : q ∈ cpQ (4 * R * h ^ 2) (y - x) := by
            show ‖quot q.2.1 (slope q.1 q.2.1) (y - x)‖ ≤ 4 * R * h ^ 2
            rw [cp_quot_sub, mul_assoc]; exact hq
          have hmem : q ∈ cpQ (4 * R * h ^ 2) (y - x) ∩
              (cpP (h ^ (12 * ε)) (D x) ∩ cpP (h ^ (12 * ε)) (D y)) := ⟨hq', hx, hy⟩
          exact le_of_eq (Set.indicator_of_mem hmem
            (fun q : Mat (l + 1) m × E l × E l => ENNReal.ofReal (f x q.1 * f y q.1))).symm
        · rw [if_neg hq, ENNReal.ofReal_zero]; exact cp_zero_le _
      · rw [if_neg hy]; exact cp_zero_le _
    · rw [if_neg hx]; exact cp_zero_le _
  -- the lower bound for all aligned pairs
  have hBm : MeasurableSet ((box (l + 1) m 1) ×ˢ (univ : Set (E l × E l))) :=
    (cp_meas_box (l + 1) m).prod MeasurableSet.univ
  have hBv : cpM l m ((box (l + 1) m 1) ×ˢ (univ : Set (E l × E l))) ≤ ENNReal.ofReal V := by
    unfold cpM
    rw [Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      hVdef, ENNReal.ofReal_mul hVb0.le, ENNReal.ofReal_mul hVw0.le]
    exact mul_le_mul' hVb (mul_le_mul' hVw hVw)
  have hlow : ENNReal.ofReal (h ^ ((l : ℝ) + 2 * m + 7 * ε) / (64 * V)) ≤ T := by
    obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = h ^ ((l : ℝ) + 2 * m + ε) := ⟨_, rfl⟩
    obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = h ^ (3 * ε) / 4 := ⟨_, rfl⟩
    have ha : 0 < a := by rw [hadef]; exact ha0
    have hQ0 : 0 < Q := by
      rw [hQdef]; exact div_pos (Real.rpow_pos_of_pos hh _) (by norm_num)
    have ht0 : 0 ≤ Q / (2 * V) := by positivity
    have hsq := cp_square (cpM l m) X (fun x => (cpP (h ^ (12 * ε)) (D x)).indicator
      (fun q => ENNReal.ofReal (f x q.1))) (fun q => ∑ x ∈ X, ∑ y ∈ X,
        (cpQ (4 * R * h ^ 2) (y - x) ∩ (cpP (h ^ (12 * ε)) (D x) ∩
        cpP (h ^ (12 * ε)) (D y))).indicator (fun q => ENNReal.ofReal (f x q.1 * f y q.1)) q)
      (ENNReal.ofReal (h ^ ((l : ℝ) + 2 * m + ε))) (ENNReal.ofReal (Q / (2 * V)))
      ((box (l + 1) m 1) ×ˢ (univ : Set (E l × E l))) hBm hcell (by
        intro q hq x _
        refine Set.indicator_apply_eq_zero.2 fun _ => ?_
        have hA : q.1 ∉ box (l + 1) m 1 := fun hA => hq ⟨hA, Set.mem_univ _⟩
        rw [H.chart x q.1 hA, ENNReal.ofReal_zero])
    have hsq' : ENNReal.ofReal a * ENNReal.ofReal (Q / (2 * V)) * ENNReal.ofReal Q ≤
        T + ENNReal.ofReal a * ENNReal.ofReal (Q / (2 * V)) ^ 2 * ENNReal.ofReal V := by
      rw [hadef, hTdef]
      refine (mul_le_mul_right ?_ _).trans (hsq.trans (add_le_add le_rfl (mul_le_mul_right hBv _)))
      rw [hQdef]; exact hQ
    rw [← ENNReal.ofReal_pow ht0, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul ha.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hsq'
    have e1 : a * (Q / (2 * V)) * Q =
        h ^ ((l : ℝ) + 2 * m + 7 * ε) / (64 * V) + a * (Q / (2 * V)) ^ 2 * V := by
      have e2 : h ^ ((l : ℝ) + 2 * m + 7 * ε) = 16 * (a * (Q * Q)) := by
        have e3 : h ^ (3 * ε) * h ^ (3 * ε) = h ^ (6 * ε) := cp_pow_mul hh _ _ _ (by ring)
        have e4 : h ^ ((l : ℝ) + 2 * m + ε) * h ^ (6 * ε) = h ^ ((l : ℝ) + 2 * m + 7 * ε) :=
          cp_pow_mul hh _ _ _ (by ring)
        rw [hadef, hQdef, ← e4, ← e3]; ring
      have hVV1 : V * V⁻¹ = 1 := mul_inv_cancel₀ hV0.ne'
      have e5 : a * (Q / (2 * V)) ^ 2 * V = a * (Q * Q) * V⁻¹ * (V * V⁻¹) / 4 := by
        first
          | ring1
          | (rw [div_pow, div_eq_mul_inv, mul_pow, mul_inv, ← inv_pow]; ring1)
          | (field_simp; ring1)
          | field_simp
      have e6 : 16 * (a * (Q * Q)) / (64 * V) = a * (Q * Q) * V⁻¹ / 4 := by
        rw [div_eq_mul_inv, mul_inv]; ring
      have e7 : a * (Q / (2 * V)) * Q = a * (Q * Q) * V⁻¹ / 2 := by
        rw [div_eq_mul_inv, mul_inv]; ring
      rw [e2, e5, e6, e7, hVV1]; ring
    rw [e1, ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hh.le _) (by positivity))
      (by positivity)] at hsq'
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsq'
  -- the upper bound
  have hPn : 0 ≤ 2 * Cn * h ^ ((l : ℝ) + 2 * m + 11 * ε) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hh.le _)
  have hPf : 0 ≤ Cf * h ^ ((l : ℝ) + 2 * m + 11 * ε) :=
    mul_nonneg hCf (Real.rpow_nonneg hh.le _)
  have hρ2 : 0 < h ^ (1 - 12 * ε) := Real.rpow_pos_of_pos hh _
  have hfarcond : 8 * (((l : ℝ) + 1) * (m + 1)) * R * h ^ 2 ≤ h ^ (1 - 12 * ε) := by
    rw [← hK₂def]
    have e2 : h ^ (1 + 12 * ε) * h ^ (1 - 12 * ε) = h ^ 2 := by
      rw [cp_pow_mul hh _ _ (2 : ℝ) (by ring), Real.rpow_two]
    have e3 : h ^ (1 + 12 * ε) ≤ h ^ ε := cp_pow_le hh h1 (by linarith)
    have e4 : K₂ * h ^ (1 + 12 * ε) ≤ 1 := by
      calc K₂ * h ^ (1 + 12 * ε) ≤ K₂ * h ^ ε := mul_le_mul_of_nonneg_left e3 hK₂
        _ = h ^ ε * K₂ := mul_comm _ _
        _ ≤ 1 := hs1
    calc K₂ * h ^ 2 = K₂ * h ^ (1 + 12 * ε) * h ^ (1 - 12 * ε) := by rw [← e2]; ring
      _ ≤ 1 * h ^ (1 - 12 * ε) := mul_le_mul_of_nonneg_right e4 hρ2.le
      _ = _ := one_mul _
  have hup := cp_upper H D hDm hDw (12 * ε) (2 * Cn * h ^ ((l : ℝ) + 2 * m + 11 * ε))
    (Cf * h ^ ((l : ℝ) + 2 * m + 11 * ε)) (ENNReal.ofReal Vb) (ENNReal.ofReal Vw) hVb hVw
    (by
      intro x hx A hA w hw
      refine (hnear ε h X f S G H x hx A hA w hw (h ^ (1 + 12 * ε))
        (Real.rpow_nonneg hh.le _)).trans ?_
      exact cp_final_near hh h1 (by linarith) hCn (by ring))
    (by
      intro x hx A hA
      refine (hfar ε h X f S G H x hx A hA (h ^ (1 - 12 * ε)) hρ2 hfarcond).trans ?_
      exact ENNReal.ofReal_le_ofReal (cp_final_far hh h1 hε (by omega) hCf))
  rw [← hTdef] at hup
  have hfin := cp_final (s := (l : ℝ) + 2 * m) hh h1 hε hV0 hK₁ hs4
  have hall : ENNReal.ofReal (h ^ ((l : ℝ) + 2 * m + 12 * ε)) +
      ENNReal.ofReal (K₁ * h ^ ((l : ℝ) + 2 * m + 11 * ε)) ≤
      pairSum l m (4 * R) (12 * ε) h X f D +
        ENNReal.ofReal (K₁ * h ^ ((l : ℝ) + 2 * m + 11 * ε)) := by
    have hK₁p : 0 ≤ K₁ * h ^ ((l : ℝ) + 2 * m + 11 * ε) :=
      mul_nonneg hK₁ (Real.rpow_nonneg hh.le _)
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg hh.le _) hK₁p]
    refine (ENNReal.ofReal_le_ofReal hfin).trans (hlow.trans (hup.trans ?_))
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    rw [← ENNReal.ofReal_mul hVw0.le, ← ENNReal.ofReal_mul hVb0.le, ← ENNReal.ofReal_mul hVb0.le,
      ← ENNReal.ofReal_mul hPn, ← ENNReal.ofReal_mul hPf,
      ← ENNReal.ofReal_add (mul_nonneg hPn (by positivity)) (mul_nonneg hPf (by positivity)),
      ← hVdef]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : Cf * h ^ ((l : ℝ) + 2 * m + 11 * ε) * (Vb * Vw) ≤
        Cf * h ^ ((l : ℝ) + 2 * m + 11 * ε) * V := mul_le_mul_of_nonneg_left hVV hPf
    calc _ ≤ 2 * Cn * h ^ ((l : ℝ) + 2 * m + 11 * ε) * V +
          Cf * h ^ ((l : ℝ) + 2 * m + 11 * ε) * V := add_le_add le_rfl h2
      _ = K₁ * h ^ ((l : ℝ) + 2 * m + 11 * ε) := by rw [hK₁def]; ring
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hall

end KPlane
