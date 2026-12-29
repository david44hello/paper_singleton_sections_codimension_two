-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.FiveDefs
public import KPlaneVisibility.FibMeas

/-!
# Thresholds for the masses in the quotient

The largest exponent that bounds the masses up to polynomial exceptions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {j l : ℕ} {Θ : Type} [MeasurableSpace Θ] {F : Fib j l Θ}
  {σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)} {K : Set (Z 3 2)} {d b C : ℝ}

/-! ### Counting cubes -/

private theorem th_sum_le {j : ℕ} {M x : Fin j → ℝ} {R : ℝ} (hM : ∀ c, |M c| ≤ 4)
    (hx : ∀ c, |x c| ≤ R) : |∑ c, M c * x c| ≤ (j : ℝ) * (4 * R) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ c ∈ (Finset.univ : Finset (Fin j)), |M c * x c| ≤ 4 * R := by
    intro c _
    rw [abs_mul]
    exact mul_le_mul (hM c) (hx c) (abs_nonneg _) (by norm_num)
  refine (Finset.sum_le_sum h).trans ?_
  simp

private theorem th_floor_mem {x : ℝ} {N : ℕ} (h : |x| ≤ N) :
    ⌊x⌋ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  have h1 := abs_le.1 h
  rw [Finset.mem_Icc]
  constructor
  · apply Int.le_floor.2
    push_cast
    exact h1.1
  · have h2 : ((⌊x⌋ : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      push_cast
      exact (Int.floor_le x).trans h1.2
    exact_mod_cast h2

private theorem th_card_Icc (N : ℕ) : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc]; omega

/-- The cubes that meet a bounded set. -/
private theorem th_cells (a b N : ℕ) : ∃ S : Finset ((Fin a → ℤ) × (Fin b → ℤ)),
    S.card ≤ (2 * N + 1) ^ (a + b) ∧ ∀ (x : Fin a → ℝ) (y : Fin b → ℝ),
      (∀ c, |x c| ≤ N) → (∀ c, |y c| ≤ N) → ((fun c ↦ ⌊x c⌋), (fun c ↦ ⌊y c⌋)) ∈ S := by
  classical
  refine ⟨(Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ
    (Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)), ?_, ?_⟩
  · rw [Finset.card_product, Fintype.card_piFinset_const, Fintype.card_piFinset_const,
      th_card_Icc, ← pow_add]
  · intro x y hx hy
    rw [Finset.mem_product]
    exact ⟨Fintype.mem_piFinset.2 fun c ↦ th_floor_mem (hx c),
      Fintype.mem_piFinset.2 fun c ↦ th_floor_mem (hy c)⟩

private theorem th_window {j : ℕ} {M x : Fin j → ℝ} {y : ℝ} {q : ℤ} (hM : ∀ c, |M c| ≤ 4)
    (h : ⌊y - ∑ c, M c * x c⌋ = q) :
    ⌊y⌋ - ⌊(q : ℝ) + ∑ c, M c * ((⌊x c⌋ : ℤ) : ℝ)⌋ ∈
      Finset.Icc (-((4 * j + 2 : ℕ) : ℤ)) ((4 * j + 2 : ℕ) : ℤ) := by
  have h1 := Int.floor_eq_iff.1 h
  have h2 : |∑ c, M c * (x c - ((⌊x c⌋ : ℤ) : ℝ))| ≤ (j : ℝ) * (4 * 1) := by
    refine th_sum_le hM fun c ↦ ?_
    rw [abs_le]
    constructor
    · linarith [Int.floor_le (x c)]
    · linarith [Int.lt_floor_add_one (x c)]
  have h3 : ∑ c, M c * (x c - ((⌊x c⌋ : ℤ) : ℝ)) =
      ∑ c, M c * x c - ∑ c, M c * ((⌊x c⌋ : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ mul_sub _ _ _
  rw [h3] at h2
  have h4 := abs_le.1 h2
  generalize ∑ c, M c * x c = s at *
  generalize ∑ c, M c * ((⌊x c⌋ : ℤ) : ℝ) = s' at *
  have a1 := Int.floor_le y
  have a2 := Int.lt_floor_add_one y
  have a3 := Int.floor_le ((q : ℝ) + s')
  have a4 := Int.lt_floor_add_one ((q : ℝ) + s')
  generalize ⌊y⌋ = u at *
  generalize ⌊(q : ℝ) + s'⌋ = v at *
  rw [Finset.mem_Icc]
  constructor
  · have : ((-((4 * j + 2 : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((u - v : ℤ) : ℝ) := by
      push_cast; linarith [h4.1, h4.2, h1.1, h1.2]
    exact_mod_cast this
  · have : ((u - v : ℤ) : ℝ) ≤ (((4 * j + 2 : ℕ) : ℤ) : ℝ) := by
      push_cast; linarith [h4.1, h4.2, h1.1, h1.2]
    exact_mod_cast this

/-- A tube about a graph meets few cubes. -/
private theorem th_count {j n : ℕ} (M : Fin n → Fin j → ℝ) (hM : ∀ b c, |M b c| ≤ 4) (N : ℕ)
    (q : Fin n → ℤ) : ∃ S : Finset ((Fin j → ℤ) × (Fin n → ℤ)),
    S.card ≤ (2 * N + 1) ^ j * (2 * (4 * j + 2) + 1) ^ n ∧ ∀ (x : Fin j → ℝ) (y : Fin n → ℝ),
      (∀ c, |x c| ≤ N) → (∀ b, ⌊y b - ∑ c, M b c * x c⌋ = q b) →
      ((fun c ↦ ⌊x c⌋), (fun b ↦ ⌊y b⌋)) ∈ S := by
  classical
  let φ : (Fin j → ℤ) × (Fin n → ℤ) → (Fin j → ℤ) × (Fin n → ℤ) := fun p ↦
    (p.1, fun b ↦ ⌊(q b : ℝ) + ∑ c, M b c * ((p.1 c : ℤ) : ℝ)⌋ + p.2 b)
  refine ⟨((Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ
    (Fintype.piFinset fun _ ↦
      Finset.Icc (-((4 * j + 2 : ℕ) : ℤ)) ((4 * j + 2 : ℕ) : ℤ))).image φ, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Fintype.card_piFinset_const, Fintype.card_piFinset_const,
      th_card_Icc, th_card_Icc]
  · intro x y hx hy
    rw [Finset.mem_image]
    refine ⟨((fun c ↦ ⌊x c⌋), fun b ↦ ⌊y b⌋ -
      ⌊(q b : ℝ) + ∑ c, M b c * ((⌊x c⌋ : ℤ) : ℝ)⌋), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨Fintype.mem_piFinset.2 fun c ↦ th_floor_mem (hx c),
        Fintype.mem_piFinset.2 fun b ↦ th_window (hM b) (hy b)⟩
    · refine Prod.ext rfl ?_
      funext b
      exact add_sub_cancel _ _

private theorem th_card1 (R i a : ℕ) :
    (2 * (2 ^ i * R) + 1) ^ a ≤ (2 * R + 1) ^ a * (2 ^ i) ^ a := by
  rw [← mul_pow]
  refine Nat.pow_le_pow_left ?_ a
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  nlinarith

/-! ### Powers of two -/

private theorem th_rpow (i : ℕ) (κ : ℝ) :
    (2 : ℝ) ^ (-(i : ℝ) * κ) = ((2 : ℝ) ^ (-κ)) ^ i := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

private theorem th_tend (C : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun i : ℕ ↦ C * (2 : ℝ) ^ (-(i : ℝ) * κ)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-κ))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (neg_lt_zero.2 hκ))).const_mul C
  rw [mul_zero] at h
  exact h.congr fun i ↦ by rw [th_rpow]

/-- It is enough to have the polynomial bound at small scales. -/
private theorem th_poly {P : ℕ → ℝ≥0∞} {T : ℝ≥0∞} {κ C : ℝ} (hκ : 0 < κ) (hT : T ≠ ∞)
    (h1 : ∀ i, P i ≤ T)
    (h2 : ∀ᶠ i : ℕ in atTop, P i ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(i : ℝ) * κ))) :
    PolyExc P := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 h2
  refine ⟨κ, max C (T.toReal * (2 : ℝ) ^ ((n : ℝ) * κ)), hκ, fun i ↦ ?_⟩
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(i : ℝ) * κ) := Real.rpow_nonneg (by norm_num) _
  rcases le_total n i with h | h
  · exact (hn i h).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h0))
  · refine (h1 i).trans ((ENNReal.ofReal_toReal hT).symm.le.trans
      (ENNReal.ofReal_le_ofReal ?_))
    have e : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * κ) * (2 : ℝ) ^ (-(i : ℝ) * κ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.one_le_rpow (by norm_num)
      have hi : (i : ℝ) ≤ n := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.2 hi) hκ.le]
    calc T.toReal = T.toReal * 1 := (mul_one _).symm
      _ ≤ T.toReal * ((2 : ℝ) ^ ((n : ℝ) * κ) * (2 : ℝ) ^ (-(i : ℝ) * κ)) :=
        mul_le_mul_of_nonneg_left e ENNReal.toReal_nonneg
      _ = T.toReal * (2 : ℝ) ^ ((n : ℝ) * κ) * (2 : ℝ) ^ (-(i : ℝ) * κ) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h0

/-- A count of cubes times a mass. -/
private theorem th_pow_mul {N D i a : ℕ} (h : N ≤ D * (2 ^ i) ^ a) (p : ℝ) :
    (N : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * p)) ≤
      ENNReal.ofReal ((D : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * (p - a))) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h' : (N : ℝ) ≤ (D : ℝ) * ((2 : ℝ) ^ i) ^ a := by exact_mod_cast h
  have e : ((2 : ℝ) ^ i) ^ a * (2 : ℝ) ^ (-(i : ℝ) * p) = (2 : ℝ) ^ (-(i : ℝ) * (p - a)) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  rw [← e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h' (Real.rpow_nonneg (by norm_num) _)

/-! ### Fibers of maps with countable range -/

private theorem th_small {X J : Type*} [MeasurableSpace X] (ν : Measure X) (g : X → J)
    (S : Finset J) (t : ℝ≥0∞) :
    ν (⋃ r ∈ S, {z | g z = r ∧ ν {w | g w = r} ≤ t}) ≤ (S.card : ℝ≥0∞) * t := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h2 : ∀ r ∈ S, ν {z | g z = r ∧ ν {w | g w = r} ≤ t} ≤ t := by
    intro r _
    by_cases hr : ν {w | g w = r} ≤ t
    · have h4 : {z | g z = r ∧ ν {w | g w = r} ≤ t} ⊆ {w | g w = r} := by
        intro z hz
        have hz' : g z = r ∧ ν {w | g w = r} ≤ t := hz
        exact hz'.1
      exact (measure_mono h4).trans hr
    · have h3 : {z | g z = r ∧ ν {w | g w = r} ≤ t} = (∅ : Set X) := by
        ext z
        simp [hr]
      rw [h3, measure_empty]
      exact bot_le
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The light fibers have small mass. -/
private theorem th_light {X I : Type*} [MeasurableSpace X] (ν : Measure X) (f : X → I)
    (S : Finset I) (hS : ν {z | f z ∉ S} = 0) (t : ℝ≥0∞) :
    ν {z | ν {w | f w = f z} ≤ t} ≤ (S.card : ℝ≥0∞) * t := by
  have h : {z | ν {w | f w = f z} ≤ t} ⊆
      {z | f z ∉ S} ∪ ⋃ r ∈ S, {z | f z = r ∧ ν {w | f w = r} ≤ t} := by
    intro z hz
    by_cases h : f z ∈ S
    · refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨f z, h, rfl, hz⟩
    · exact Or.inl h
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  rw [hS, zero_add]
  exact th_small ν f S t

/-- If each fiber of `f` meets few fibers of `g`, heavy fibers of `f` come from heavy ones of `g`. -/
private theorem th_split {X I J : Type*} [MeasurableSpace X] [Countable I] (ν : Measure X)
    [IsFiniteMeasure ν] (f : X → I) (g : X → J) (hf : ∀ q, MeasurableSet {z | f z = q})
    {K : Set X} (hK : ν Kᶜ = 0) {N : ℕ} {t s : ℝ≥0∞} (hs : 2 * ((N : ℝ≥0∞) * t) ≤ s)
    (hS : ∀ q, ∃ S : Finset J, S.card ≤ N ∧ ∀ z ∈ K, f z = q → g z ∈ S) :
    ν {z | s < ν {w | f w = f z}} ≤ 2 * ν {z | t < ν {w | g w = g z}} := by
  have h1 : ∀ q, s < ν {w | f w = q} →
      ν {w | f w = q} ≤ 2 * ν ({w | f w = q} ∩ {z | t < ν {w | g w = g z}}) := by
    intro q hq
    obtain ⟨S, hSN, hS'⟩ := hS q
    have h : {w | f w = q} ⊆ ({w | f w = q} ∩ {z | t < ν {w | g w = g z}}) ∪
        (Kᶜ ∪ ⋃ r ∈ S, {z | g z = r ∧ ν {w | g w = r} ≤ t}) := by
      intro z hz
      by_cases hb : t < ν {w | g w = g z}
      · exact Or.inl ⟨hz, hb⟩
      · refine Or.inr ?_
        by_cases hk : z ∈ K
        · refine Or.inr ?_
          simp only [Set.mem_iUnion]
          exact ⟨g z, hS' z hk hz, rfl, not_lt.1 hb⟩
        · exact Or.inl hk
    have h2 : ν {w | f w = q} ≤
        ν ({w | f w = q} ∩ {z | t < ν {w | g w = g z}}) + (N : ℝ≥0∞) * t := by
      refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
      refine add_le_add le_rfl ((measure_union_le _ _).trans ?_)
      rw [hK, zero_add]
      refine (th_small ν g S t).trans ?_
      exact mul_le_mul' (by exact_mod_cast hSN) le_rfl
    refine ENNReal.le_of_add_le_add_right (measure_ne_top ν {w | f w = q}) ?_
    calc ν {w | f w = q} + ν {w | f w = q} = 2 * ν {w | f w = q} := (two_mul _).symm
      _ ≤ 2 * (ν ({w | f w = q} ∩ {z | t < ν {w | g w = g z}}) + (N : ℝ≥0∞) * t) :=
        mul_le_mul' le_rfl h2
      _ = 2 * ν ({w | f w = q} ∩ {z | t < ν {w | g w = g z}}) + 2 * ((N : ℝ≥0∞) * t) :=
        mul_add _ _ _
      _ ≤ _ := add_le_add le_rfl (hs.trans hq.le)
  have h3 : {z | s < ν {w | f w = f z}} ⊆ ⋃ q, {z | f z = q ∧ s < ν {w | f w = q}} := by
    intro z hz
    simp only [Set.mem_iUnion]
    exact ⟨f z, rfl, hz⟩
  have h4 : ∀ q, ν {z | f z = q ∧ s < ν {w | f w = q}} ≤
      2 * (ν.restrict {z | t < ν {w | g w = g z}}) {w | f w = q} := by
    intro q
    rw [Measure.restrict_apply (hf q)]
    by_cases hq : s < ν {w | f w = q}
    · have h6 : {z | f z = q ∧ s < ν {w | f w = q}} ⊆ {w | f w = q} := by
        intro z hz
        have hz' : f z = q ∧ s < ν {w | f w = q} := hz
        exact hz'.1
      exact (measure_mono h6).trans (h1 q hq)
    · have h5 : {z | f z = q ∧ s < ν {w | f w = q}} = (∅ : Set X) := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hq h.2
      rw [h5, measure_empty]
      exact bot_le
  refine (measure_mono h3).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h4).trans ?_))
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  refine (tsum_measure_le_measure_univ (fun q ↦ (hf q).nullMeasurableSet) ?_).trans ?_
  · intro q r hqr
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun z hz hz' ↦ hqr ?_)
    have e1 : f z = q := hz
    have e2 : f z = r := hz'
    exact e1.symm.trans e2
  · rw [Measure.restrict_apply_univ]

/-! ### Measurability and coordinates -/

private theorem th_cell_meas {k m : ℕ} (i : ℕ) (q : (Fin k → ℤ) × (Fin m → ℤ)) :
    MeasurableSet {z : Z k m | cell i z = q} := by
  have h1 : ∀ a, Measurable fun z : Z k m ↦ ⌊(2 : ℝ) ^ i * z.1 a⌋ := by
    intro a
    have hc : Continuous fun z : Z k m ↦ (2 : ℝ) ^ i * z.1 a := by fun_prop
    exact Int.measurable_floor.comp hc.measurable
  have h2 : ∀ a, Measurable fun z : Z k m ↦ ⌊(2 : ℝ) ^ i * z.2 a⌋ := by
    intro a
    have hc : Continuous fun z : Z k m ↦ (2 : ℝ) ^ i * z.2 a := by fun_prop
    exact Int.measurable_floor.comp hc.measurable
  have h : Measurable (cell i : Z k m → (Fin k → ℤ) × (Fin m → ℤ)) :=
    (measurable_pi_iff.2 h1).prodMk (measurable_pi_iff.2 h2)
  exact h (measurableSet_singleton q)

private theorem th_box_compact (a b : ℕ) (r : ℝ) :
    IsCompact {A : Fin b → Fin a → ℝ | ∀ i c, |A i c| ≤ r} := by
  have h : {A : Fin b → Fin a → ℝ | ∀ i c, |A i c| ≤ r} =
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-r) r := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]
  rw [h]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem th_box_meas (a b : ℕ) (r : ℝ) : MeasurableSet (box a b r) :=
  (th_box_compact a b r).measurableSet

private theorem th_box_fin (a b : ℕ) (r : ℝ) : (volume : Measure (Mat a b)) (box a b r) ≠ ∞ := by
  have h : (volume : Measure (Fin b → Fin a → ℝ)) {A | ∀ i c, |A i c| ≤ r} ≠ ∞ :=
    (th_box_compact a b r).measure_lt_top.ne
  exact h

private theorem th_PA {k n : ℕ} (A : Mat k n) (z : Z k n) (b : Fin n) :
    (PA A z) b = z.2 b - ∑ c, A b c * z.1 c := by
  first
  | (simp [PA, Matrix.mulVec, dotProduct]; done)
  | rfl

private theorem th_glue_left {k n : ℕ} (z : Z k n) (a : Fin k) :
    (glue k n z) (Fin.castAdd n a) = z.1 a :=
  Fin.append_left (fun i ↦ z.1 i) (fun i ↦ z.2 i) a

private theorem th_glue_right {k n : ℕ} (z : Z k n) (a : Fin n) :
    (glue k n z) (Fin.natAdd k a) = z.2 a :=
  Fin.append_right (fun i ↦ z.1 i) (fun i ↦ z.2 i) a

private theorem th_coord {k n : ℕ} {z : Z k n} {R : ℝ} (h : ‖z‖ ≤ R) :
    (∀ a, |z.1 a| ≤ R) ∧ ∀ a, |z.2 a| ≤ R := by
  constructor
  · intro a
    have h1 := PiLp.norm_apply_le z.1 a
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((norm_fst_le z).trans h)
  · intro a
    have h1 := PiLp.norm_apply_le z.2 a
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((norm_snd_le z).trans h)

private theorem th_scale {R : ℕ} {x : ℝ} (h : |x| ≤ R) (i : ℕ) :
    |(2 : ℝ) ^ i * x| ≤ ((2 ^ i * R : ℕ) : ℝ) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  rw [abs_mul, abs_of_pos h2]
  push_cast
  exact mul_le_mul_of_nonneg_left h h2.le

private theorem th_lt_iff {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {a : ℝ} (ha : 0 ≤ a) (S : Set X) : a < ν.real S ↔ ENNReal.ofReal a < ν S :=
  (ENNReal.ofReal_lt_iff_lt_toReal ha (measure_ne_top ν S)).symm
/-! ### Fibrations -/

private theorem th_quo_meas (hF : IsFib F) (θ : Θ) : Measurable (F.quo θ) :=
  hF.quo_meas.comp (measurable_prodMk_left (x := θ))

private theorem th_fib_compl (hF : IsFib F) (hD : FiveData K σ d b C) (θ : Θ) :
    F.fib σ θ Kᶜ = 0 := by
  have hj : Measurable (F.join θ) := hF.join_meas.comp (measurable_prodMk_left (x := θ))
  have hm : Measurable fun B : Mat l 2 ↦ σ (F.join θ B) := σ.measurable.comp hj
  have h : ∀ B, σ (F.join θ B) Kᶜ = 0 := by
    intro B
    obtain ⟨S, _, hS, h0⟩ := hD.test.carrier (F.join θ B)
    refine measure_mono_null (Set.compl_subset_compl.2 fun z hz ↦ ?_) h0
    have h1 : z ∈ K ∧ ∀ w ∈ K, PA (F.join θ B) w = PA (F.join θ B) z → w = z := hS hz
    exact h1.1
  unfold Fib.fib
  rw [Measure.bind_apply hD.compact.isClosed.measurableSet.compl hm.aemeasurable]
  simp [h]

/-- The measure of the good directions is finite. -/
private theorem th_int (hF : IsFib F) : ∃ W : ℝ≥0∞, W ≠ ∞ ∧ ∀ (g : Θ → ℝ≥0∞) (a : ℝ≥0∞),
    (∀ θ ∈ F.good, F.mat θ ∈ box j (l + 2) 4 → g θ ≤ a) →
    (∀ θ ∈ F.good, F.mat θ ∉ box j (l + 2) 4 → g θ = 0) → ∫⁻ θ, g θ ∂F.dir ≤ a * W := by
  refine ⟨8 * volume (box j (l + 2) 4), ENNReal.mul_ne_top (by norm_num) (th_box_fin _ _ _), ?_⟩
  intro g a h1 h2
  have hg : ∀ᵐ θ ∂F.dir, θ ∈ F.good := by
    rw [ae_iff]
    exact hF.dir_good
  have h3 : ∀ᵐ θ ∂F.dir, g θ ≤ (box j (l + 2) 4).indicator (fun _ ↦ a) (F.mat θ) := by
    filter_upwards [hg] with θ hθ
    by_cases hm : F.mat θ ∈ box j (l + 2) 4
    · rw [Set.indicator_of_mem hm]
      exact h1 θ hθ hm
    · rw [Set.indicator_of_notMem hm, h2 θ hθ hm]
  refine (lintegral_mono_ae h3).trans ?_
  refine (hF.mat_le ((box j (l + 2) 4).indicator fun _ ↦ a)
    (measurable_const.indicator (th_box_meas _ _ _))).trans ?_
  rw [lintegral_indicator_const (th_box_meas _ _ _)]
  exact (mul_left_comm _ _ _).le

private theorem th_quo_coord (hF : IsFib F) (θ : Θ) (z : Z 3 2) (e : Fin (l + 2)) :
    (glue l 2 (F.quo θ z)) e = (F.reg z).2 e - ∑ c, F.mat θ e c * (F.reg z).1 c := by
  rw [← hF.PA_mat, th_PA]

private theorem th_radius (hF : IsFib F) (hK : IsCompact K) :
    ∃ R : ℕ, ∀ z ∈ K, ‖F.reg z‖ ≤ R := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine ⟨⌈3 * r⌉₊, fun z hz ↦ ?_⟩
  have h1 := (hF.reg_norm z).1
  have h2 := hr z hz
  have h3 := Nat.le_ceil (3 * r)
  linarith

/-- The cubes of the quotient that meet the image of `K`. -/
private theorem th_out_cells (hF : IsFib F) (hK : IsCompact K) : ∃ D : ℕ, ∀ i : ℕ,
    ∃ S : Finset ((Fin l → ℤ) × (Fin 2 → ℤ)), S.card ≤ D * (2 ^ i) ^ (l + 2) ∧
      ∀ θ, F.mat θ ∈ box j (l + 2) 4 → ∀ z ∈ K, cell i (F.quo θ z) ∈ S := by
  obtain ⟨R, hR⟩ := th_radius hF hK
  refine ⟨(2 * (R + j * (4 * R)) + 1) ^ (l + 2), fun i ↦ ?_⟩
  obtain ⟨S, hS, h⟩ := th_cells l 2 (2 ^ i * (R + j * (4 * R)))
  refine ⟨S, hS.trans (th_card1 _ _ _), fun θ hθ z hz ↦ ?_⟩
  have hM : ∀ e c, |F.mat θ e c| ≤ 4 := hθ
  have hc := th_coord (hR z hz)
  have h1 : ∀ e, |(glue l 2 (F.quo θ z)) e| ≤ ((R + j * (4 * R) : ℕ) : ℝ) := by
    intro e
    rw [th_quo_coord hF]
    have h2 := abs_le.1 (th_sum_le (hM e) hc.1)
    have h3 := abs_le.1 (hc.2 e)
    push_cast
    rw [abs_le]
    constructor
    · linarith [h2.2, h3.1]
    · linarith [h2.1, h3.2]
  refine h (fun a ↦ (2 : ℝ) ^ i * (F.quo θ z).1 a) (fun a ↦ (2 : ℝ) ^ i * (F.quo θ z).2 a)
    (fun a ↦ ?_) (fun a ↦ ?_)
  · have h4 := h1 (Fin.castAdd 2 a)
    rw [th_glue_left] at h4
    exact th_scale h4 i
  · have h4 := h1 (Fin.natAdd l a)
    rw [th_glue_right] at h4
    exact th_scale h4 i

/-- A tube about a `j`-plane meets at most `D 2^{ij}` cubes in `K`. -/
private theorem th_tube (hF : IsFib F) (hK : IsCompact K) : ∃ D : ℕ, ∀ i : ℕ, ∃ N : ℕ,
    N ≤ D * (2 ^ i) ^ j ∧ ∀ θ, F.mat θ ∈ box j (l + 2) 4 → ∀ q : (Fin l → ℤ) × (Fin 2 → ℤ),
      ∃ S : Finset ((Fin j → ℤ) × (Fin (l + 2) → ℤ)), S.card ≤ N ∧
        ∀ z ∈ K, cell i (F.quo θ z) = q → cell i (F.reg z) ∈ S := by
  obtain ⟨R, hR⟩ := th_radius hF hK
  refine ⟨(2 * R + 1) ^ j * (2 * (4 * j + 2) + 1) ^ (l + 2), fun i ↦
    ⟨(2 * (2 ^ i * R) + 1) ^ j * (2 * (4 * j + 2) + 1) ^ (l + 2), ?_, fun θ hθ q ↦ ?_⟩⟩
  · calc (2 * (2 ^ i * R) + 1) ^ j * (2 * (4 * j + 2) + 1) ^ (l + 2)
        ≤ ((2 * R + 1) ^ j * (2 ^ i) ^ j) * (2 * (4 * j + 2) + 1) ^ (l + 2) :=
          Nat.mul_le_mul_right _ (th_card1 _ _ _)
      _ = _ := by ring
  · have hM : ∀ e c, |F.mat θ e c| ≤ 4 := hθ
    obtain ⟨S, hS, h⟩ := th_count (fun e c ↦ F.mat θ e c) hM (2 ^ i * R) (Fin.append q.1 q.2)
    refine ⟨S, hS, fun z hz hq ↦ ?_⟩
    have hc := th_coord (hR z hz)
    refine h (fun c ↦ (2 : ℝ) ^ i * (F.reg z).1 c) (fun e ↦ (2 : ℝ) ^ i * (F.reg z).2 e)
      (fun c ↦ th_scale (hc.1 c) i) (fun e ↦ ?_)
    have h1 : (2 : ℝ) ^ i * (F.reg z).2 e - ∑ c, F.mat θ e c * ((2 : ℝ) ^ i * (F.reg z).1 c) =
        (2 : ℝ) ^ i * (glue l 2 (F.quo θ z)) e := by
      rw [th_quo_coord hF, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    have h2 : ∀ e : Fin (l + 2), ⌊(2 : ℝ) ^ i * (glue l 2 (F.quo θ z)) e⌋ =
        (Fin.append q.1 q.2 : Fin (l + 2) → ℤ) e := by
      intro e
      refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) e
      · rw [th_glue_left, Fin.append_left, ← hq]
        rfl
      · rw [th_glue_right, Fin.append_right, ← hq]
        rfl
    exact (congrArg Int.floor h1).trans (h2 e)

/-! ### The events -/

/-- The mass of the points whose cubes in the quotient are heavy. -/
private noncomputable def thP (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2))
    (p : ℝ) (i : ℕ) : ℝ≥0∞ :=
  F.prob σ fun θ _ z ↦ (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)

/-- The total mass. -/
private noncomputable def thT (F : Fib j l Θ) (σ : ProbabilityTheory.Kernel (Mat 3 2) (Z 3 2)) :
    ℝ≥0∞ := F.prob σ fun _ _ _ ↦ True

private theorem th_P_le_T (p : ℝ) (i : ℕ) : thP F σ p i ≤ thT F σ :=
  prob_mono fun _ _ _ _ ↦ trivial

private theorem th_P_mono {p p' : ℝ} (h : p ≤ p') (i : ℕ) : thP F σ p i ≤ thP F σ p' i := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : (2 : ℝ) ^ (-(i : ℝ) * p') ≤ (2 : ℝ) ^ (-(i : ℝ) * p) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg hi (sub_nonneg.2 h)]
  refine prob_mono fun θ B z hz ↦ ?_
  have hz' : (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z) := hz
  exact lt_of_le_of_lt h1 hz'

private theorem th_fib_fin (hF : IsFib F) (hD : FiveData K σ d b C) {θ : Θ} (hθ : θ ∈ F.good) :
    IsFiniteMeasure (F.fib σ θ) :=
  ⟨lt_of_le_of_lt (fib_univ_le hF hD.test.mass_le hD.test.chart hθ).1 (by norm_num)⟩

private theorem th_fib_zero (hF : IsFib F) (hD : FiveData K σ d b C) {θ : Θ} (hθ : θ ∈ F.good)
    (hm : F.mat θ ∉ box j (l + 2) 4) (S : Set (Z 3 2)) : F.fib σ θ S = 0 := by
  rw [(fib_univ_le hF hD.test.mass_le hD.test.chart hθ).2 hm]
  simp

private theorem th_out_real (hF : IsFib F) (θ : Θ) (i : ℕ) (z : Z 3 2) :
    cm i (F.out σ θ) (F.quo θ z) =
      (F.fib σ θ).real {w | cell i (F.quo θ w) = cell i (F.quo θ z)} := by
  have h : (F.out σ θ) {w | cell i w = cell i (F.quo θ z)} =
      F.fib σ θ {w | cell i (F.quo θ w) = cell i (F.quo θ z)} :=
    Measure.map_apply (th_quo_meas hF θ) (th_cell_meas i _)
  exact congrArg ENNReal.toReal h

private theorem th_ev_out (hF : IsFib F) (hD : FiveData K σ d b C) {θ : Θ} (hθ : θ ∈ F.good)
    (i : ℕ) (p : ℝ) (z : Z 3 2) :
    (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z) ↔
      ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * p)) <
        F.fib σ θ {w | cell i (F.quo θ w) = cell i (F.quo θ z)} := by
  haveI := th_fib_fin hF hD hθ
  rw [th_out_real hF]
  exact th_lt_iff _ (Real.rpow_nonneg (by norm_num) _) _

private theorem th_ev_fib (hF : IsFib F) (hD : FiveData K σ d b C) {θ : Θ} (hθ : θ ∈ F.good)
    (i : ℕ) (p : ℝ) (z : Z 3 2) :
    (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.fib σ θ) z ↔
      ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * p)) <
        F.fib σ θ {w | cell i (F.reg w) = cell i (F.reg z)} := by
  haveI := th_fib_fin hF hD hθ
  have h : {w | cell i (F.reg w) = cell i (F.reg z)} = cube i (cell i z) := by
    ext w
    exact hF.reg_cell i w z
  rw [h]
  exact th_lt_iff _ (Real.rpow_nonneg (by norm_num) _) _

private theorem th_meas_out (hF : IsFib F) (hD : FiveData K σ d b C) (p : ℝ) (i : ℕ) :
    MeasurableSet {x : Θ × Z 3 2 |
      (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ x.1) (F.quo x.1 x.2)} := by
  have h : Measurable fun x : Θ × Z 3 2 ↦ cm i (F.out σ x.1) (F.quo x.1 x.2) :=
    (measurable_cm_out hF hD.test.mass_le hD.test.chart i).comp
      (measurable_fst.prodMk hF.quo_meas)
  exact measurableSet_lt measurable_const h

private theorem th_P_eq (hF : IsFib F) (hD : FiveData K σ d b C) (p : ℝ) (i : ℕ) :
    thP F σ p i = ∫⁻ θ, F.fib σ θ
      {z | (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)} ∂F.dir :=
  prob_eq_fib (Ev := fun θ z ↦ (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z))
    hF hD.test.mass_le (th_meas_out hF hD p i)

private theorem th_T_fin (hF : IsFib F) (hD : FiveData K σ d b C) : thT F σ ≠ ∞ := by
  obtain ⟨W, hW, h⟩ := th_int hF
  have e : thT F σ = ∫⁻ θ, F.fib σ θ {z | (fun (_ : Θ) (_ : Z 3 2) ↦ True) θ z} ∂F.dir :=
    prob_eq_fib (Ev := fun _ _ ↦ True) hF hD.test.mass_le (by simp)
  rw [e]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (16 : ℝ≥0∞) ≠ ∞) hW)
    (h _ 16 (fun θ hθ _ ↦ ?_) fun θ hθ hm ↦ th_fib_zero hF hD hθ hm _)
  exact (measure_mono (Set.subset_univ _)).trans
    (fib_univ_le hF hD.test.mass_le hD.test.chart hθ).1

private theorem th_T_ne (hF : IsFib F) (hD : FiveData K σ d b C) : thT F σ ≠ 0 := by
  intro hT
  obtain ⟨c, hc, _, h⟩ := prob_point (σ := σ) hF hD.test.chart
  have h1 : F.prob σ (fun _ _ z ↦ z ∈ (Set.univ : Set (Z 3 2))) ≤ thT F σ :=
    prob_mono fun _ _ _ _ ↦ trivial
  rw [h _ MeasurableSet.univ, hT] at h1
  rcases mul_eq_zero.1 (le_antisymm h1 bot_le) with h2 | h2
  · exact hc h2
  · exact hD.ne (Measure.measure_univ_eq_zero.1 h2)

/-! ### Exponents outside `[0, l + 2]` -/

private theorem th_neg (hF : IsFib F) (hD : FiveData K σ d b C) {p : ℝ} (hp : p < 0) :
    PolyExc (thP F σ p) := by
  obtain ⟨W, _, hW⟩ := th_int hF
  refine th_poly (κ := 1) (C := 1) one_pos (th_T_fin hF hD) (th_P_le_T p) ?_
  filter_upwards [eventually_ge_atTop ⌈4 / (-p)⌉₊] with i hi
  have hi' : 4 / (-p) ≤ (i : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hi)
  have h4 : (4 : ℝ) ≤ (i : ℝ) * (-p) := (div_le_iff₀ (neg_pos.2 hp)).1 hi'
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (-(i : ℝ) * p) := by
    have e : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [e]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  rw [th_P_eq hF hD]
  refine (hW _ 0 (fun θ hθ _ ↦ ?_) fun θ hθ hm ↦ th_fib_zero hF hD hθ hm _).trans (by simp)
  have h0 : {z | (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun z hz ↦ ?_
    have h1 := (th_ev_out hF hD hθ i p z).1 hz
    have h2 := (h1.trans_le (measure_mono (Set.subset_univ _))).trans_le
      (fib_univ_le hF hD.test.mass_le hD.test.chart hθ).1
    have h3 : (16 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * p)) := by
      have e : (16 : ℝ≥0∞) = ENNReal.ofReal 16 := by simp
      rw [e]
      exact ENNReal.ofReal_le_ofReal h16
    exact absurd h2 (not_lt.2 h3)
  rw [h0, measure_empty]

private theorem th_large (hF : IsFib F) (hD : FiveData K σ d b C) {p : ℝ}
    (hp : (l : ℝ) + 2 < p) : ¬ PolyExc (thP F σ p) := by
  rintro ⟨κ, C', hκ, hP⟩
  obtain ⟨W, hWt, hW⟩ := th_int hF
  obtain ⟨D, hD'⟩ := th_out_cells hF hD.compact
  have hδ : 0 < p - ((l + 2 : ℕ) : ℝ) := by push_cast; linarith
  have h1 : ∀ i : ℕ, thT F σ ≤ ENNReal.ofReal (C' * (2 : ℝ) ^ (-(i : ℝ) * κ)) +
      ENNReal.ofReal ((D : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * (p - ((l + 2 : ℕ) : ℝ)))) * W := by
    intro i
    obtain ⟨S, hS, hSm⟩ := hD' i
    have h2 : thT F σ ≤ F.prob σ (fun θ _ z ↦
        (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z) ∨
          ¬ (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)) :=
      prob_mono fun _ _ _ _ ↦ em _
    have hme : MeasurableSet {x : (Θ × Mat l 2) × Z 3 2 |
        (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ x.1.1) (F.quo x.1.1 x.2)} := by
      have h : Measurable fun x : (Θ × Mat l 2) × Z 3 2 ↦ (x.1.1, x.2) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      exact h (th_meas_out hF hD p i)
    have h3 := prob_or (F := F) (σ := σ)
      (Ev := fun θ _ z ↦ (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z))
      (Ev' := fun θ _ z ↦ ¬ (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z))
      hF hD.test.mass_le hme
    refine h2.trans (h3.trans (add_le_add (hP i) ?_))
    have h4 : F.prob σ (fun θ _ z ↦
        ¬ (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)) =
        ∫⁻ θ, F.fib σ θ
          {z | ¬ (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)} ∂F.dir :=
      prob_eq_fib (F := F) (σ := σ)
        (Ev := fun θ z ↦ ¬ (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z))
        hF hD.test.mass_le (th_meas_out hF hD p i).compl
    refine h4.le.trans ?_
    refine hW _ _ (fun θ hθ hm ↦ ?_) fun θ hθ hm ↦ th_fib_zero hF hD hθ hm _
    have h5 : {z | ¬ (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)} ⊆
        {z | F.fib σ θ {w | cell i (F.quo θ w) = cell i (F.quo θ z)} ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * p))} := by
      intro z hz
      exact not_lt.1 fun h ↦ hz ((th_ev_out hF hD hθ i p z).2 h)
    have h6 : F.fib σ θ {z | cell i (F.quo θ z) ∉ S} = 0 := by
      have h7 : {z | cell i (F.quo θ z) ∉ S} ⊆ Kᶜ := by
        intro z hz
        have hz' : cell i (F.quo θ z) ∉ S := hz
        exact (Set.mem_compl_iff K z).2 fun hk ↦ hz' (hSm θ hm z hk)
      exact measure_mono_null h7 (th_fib_compl hF hD θ)
    exact (measure_mono h5).trans ((th_light (F.fib σ θ) (fun z ↦ cell i (F.quo θ z)) S h6 _).trans
      (th_pow_mul hS p))
  have t1 := ENNReal.tendsto_ofReal (th_tend C' hκ)
  have t2 := ENNReal.Tendsto.mul_const (b := W) (ENNReal.tendsto_ofReal (th_tend (D : ℝ) hδ))
    (Or.inr hWt)
  have t3 := t1.add t2
  rw [ENNReal.ofReal_zero, zero_mul, add_zero] at t3
  exact th_T_ne hF hD (le_antisymm (ge_of_tendsto' t3 h1) bot_le)

theorem exists_threshold (hF : IsFib F) (hD : FiveData K σ d b C) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ (l : ℝ) + 2 ∧ F.Low σ a ∧ F.Often σ a := by
  have hb : ∀ p ∈ {p : ℝ | PolyExc (thP F σ p)}, p ≤ (l : ℝ) + 2 := by
    intro p hp
    by_contra h
    exact th_large hF hD (not_le.1 h) hp
  have hB : BddAbove {p : ℝ | PolyExc (thP F σ p)} := ⟨(l : ℝ) + 2, hb⟩
  have hn : ∀ p : ℝ, p < 0 → p ∈ {p : ℝ | PolyExc (thP F σ p)} := fun p hp ↦ th_neg hF hD hp
  have hne : {p : ℝ | PolyExc (thP F σ p)}.Nonempty := ⟨-1, hn (-1) (by norm_num)⟩
  refine ⟨sSup {p : ℝ | PolyExc (thP F σ p)}, ?_, csSup_le hne hb, ?_, ?_⟩
  · by_contra h
    have h0 := not_le.1 h
    have h1 := le_csSup hB (hn (sSup {p : ℝ | PolyExc (thP F σ p)} / 2) (by linarith))
    linarith
  · intro p hp
    obtain ⟨p', hp', hlt⟩ := exists_lt_of_lt_csSup hne hp
    obtain ⟨κ, C', hκ, h⟩ := hp'
    exact ⟨κ, C', hκ, fun i ↦ (th_P_mono hlt.le i).trans (h i)⟩
  · intro p hp η hη
    by_contra h
    have h1 := Filter.not_frequently.1 h
    have h2 : PolyExc (thP F σ p) := by
      refine th_poly (κ := η) (C := 1) hη (th_T_fin hF hD) (th_P_le_T p) ?_
      filter_upwards [h1] with i hi
      rw [one_mul]
      exact (not_le.1 hi).le
    exact absurd (le_csSup hB h2) (not_le.2 hp)

/-- A tube about a `j`-plane consists of `2^{ij}` cubes, so a bound for the cubes gives one for the
quotient. -/
theorem low_of_fib (hF : IsFib F) (hD : FiveData K σ d b C) {c : ℝ}
    (hc : ∀ p < c, PolyExc fun i ↦ F.prob σ fun θ _ z ↦
      (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.fib σ θ) z) : F.Low σ (c - j) := by
  intro p hp
  obtain ⟨δ, hδ, hpc⟩ : ∃ δ : ℝ, 0 < δ ∧ p + j + δ < c :=
    ⟨(c - j - p) / 2, by linarith, by linarith⟩
  obtain ⟨κ, C', hκ, hP⟩ := hc (p + j + δ) hpc
  obtain ⟨D, hD'⟩ := th_tube hF hD.compact
  have hev : ∀ᶠ i : ℕ in atTop, (2 * (D : ℝ)) * (2 : ℝ) ^ (-(i : ℝ) * δ) < 1 :=
    (tendsto_order.1 (th_tend (2 * (D : ℝ)) hδ)).2 1 one_pos
  have hmain : PolyExc (thP F σ p) := by
    refine th_poly (κ := κ) (C := 2 * C') hκ (th_T_fin hF hD) (th_P_le_T p) ?_
    filter_upwards [hev] with i hi
    obtain ⟨N, hN, hS⟩ := hD' i
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    have hs : 2 * ((N : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (p + j + δ)))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * p)) := by
      refine (mul_le_mul' le_rfl (th_pow_mul hN (p + j + δ))).trans ?_
      rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      have e : (2 : ℝ) ^ (-(i : ℝ) * (p + j + δ - j)) =
          (2 : ℝ) ^ (-(i : ℝ) * δ) * (2 : ℝ) ^ (-(i : ℝ) * p) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      calc 2 * ((D : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * (p + j + δ - j)))
          = (2 * (D : ℝ)) * (2 : ℝ) ^ (-(i : ℝ) * δ) * (2 : ℝ) ^ (-(i : ℝ) * p) := by
            rw [e]; ring
        _ ≤ 1 * (2 : ℝ) ^ (-(i : ℝ) * p) :=
            mul_le_mul_of_nonneg_right hi.le (Real.rpow_nonneg (by norm_num) _)
        _ = _ := one_mul _
    have hm : MeasurableSet {x : Θ × Z 3 2 |
        (2 : ℝ) ^ (-(i : ℝ) * (p + j + δ)) < cm i (F.fib σ x.1) x.2} :=
      measurableSet_lt measurable_const (measurable_cm_fib hF hD.test.mass_le hD.test.chart i)
    have h3 : F.prob σ (fun θ _ z ↦
        (2 : ℝ) ^ (-(i : ℝ) * (p + j + δ)) < cm i (F.fib σ θ) z) =
        ∫⁻ θ, F.fib σ θ
          {z | (2 : ℝ) ^ (-(i : ℝ) * (p + j + δ)) < cm i (F.fib σ θ) z} ∂F.dir :=
      prob_eq_fib (F := F) (σ := σ)
        (Ev := fun θ z ↦ (2 : ℝ) ^ (-(i : ℝ) * (p + j + δ)) < cm i (F.fib σ θ) z)
        hF hD.test.mass_le hm
    have h4 : ∫⁻ θ, F.fib σ θ
        {z | (2 : ℝ) ^ (-(i : ℝ) * (p + j + δ)) < cm i (F.fib σ θ) z} ∂F.dir ≤
        ENNReal.ofReal (C' * (2 : ℝ) ^ (-(i : ℝ) * κ)) := h3.symm.le.trans (hP i)
    have hg : ∀ᵐ θ ∂F.dir, θ ∈ F.good := by
      rw [ae_iff]
      exact hF.dir_good
    have h5 : ∀ᵐ θ ∂F.dir,
        F.fib σ θ {z | (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)} ≤
          2 * F.fib σ θ {z | (2 : ℝ) ^ (-(i : ℝ) * (p + j + δ)) < cm i (F.fib σ θ) z} := by
      filter_upwards [hg] with θ hθ
      by_cases hmat : F.mat θ ∈ box j (l + 2) 4
      · haveI := th_fib_fin hF hD hθ
        have a1 : {z | (2 : ℝ) ^ (-(i : ℝ) * p) < cm i (F.out σ θ) (F.quo θ z)} =
            {z | ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * p)) <
              F.fib σ θ {w | cell i (F.quo θ w) = cell i (F.quo θ z)}} := by
          ext z
          exact th_ev_out hF hD hθ i p z
        have a2 : {z | (2 : ℝ) ^ (-(i : ℝ) * (p + j + δ)) < cm i (F.fib σ θ) z} =
            {z | ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ) * (p + j + δ))) <
              F.fib σ θ {w | cell i (F.reg w) = cell i (F.reg z)}} := by
          ext z
          exact th_ev_fib hF hD hθ i (p + j + δ) z
        rw [a1, a2]
        exact th_split (F.fib σ θ) (fun z ↦ cell i (F.quo θ z)) (fun z ↦ cell i (F.reg z))
          (fun q ↦ th_quo_meas hF θ (th_cell_meas i q)) (th_fib_compl hF hD θ) hs (hS θ hmat)
      · rw [th_fib_zero hF hD hθ hmat]
        exact bot_le
    rw [th_P_eq hF hD]
    refine (lintegral_mono_ae h5).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞), mul_assoc,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← h2]
    exact mul_le_mul' le_rfl h4
  exact hmain

end KPlane
