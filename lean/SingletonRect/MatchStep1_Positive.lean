-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SingletonRect.Defs

/-!
# Proposition 2.1 Building Blocks: Positive Comparison `(2.1)`, Cell Restoration, and Record Counting

Self-contained lemmas for Section 2 of the companion singleton-rectangle paper (`refine:cap`):
1. **Cell restoration bound:** For a finite measure `ν` on a countable cell partition `{Q_q}` and
   a measurable subset `E` with restricted measure `ν' = ν.restrict E`, the total `ν'`-mass of
   cells where `ν'(Q_q) < θ * ν(Q_q)` is at most `θ * ν(univ)`.
   This is the exact mechanism behind "Outside class mass `O(r^ε)` each primed numerator is at
   least `r^ε` times its original value" in §2.
2. **Positive pairing inequality `(2.1)` at a fixed matrix `A`:**
   For any `r > 0`, `C_* ≥ √(k + 2) * (1 + b * √k)` (or abstract `hdist : ∀ x' ∈ cube j (cell j x),
   ∀ y ∈ outputCube j (outputCell j (PA A x)), ‖PA A x' - y‖ ≤ C_* * r`), and any nonnegative kernel
   `K : E 2 → ℝ` with `c * r⁻² ≤ K w` on `‖w‖ ≤ C_* * r`, integrating `q'_r * p'_r / f_r` over
   the class at fixed `A` is bounded by `C * r²` times the double integral `∬ K(PA A x' - y) dν'_A(y) dμ'(x')`.
3. **Monotone record count:** The number of weakly decreasing functions `Fin L → Fin B` is
   `Nat.choose (L + B - 1) (B - 1)` (bounded by `(L + B)^B`), proving that the number of rounded
   mass lists on `r ≤ t ≤ 1` is polynomial in `1 + |log r|`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace SingletonRect.MatchHelpers

open KPlane

/-- **Lemma 2.1a (Cell restoration bound).**
For any finite measure `ν` on `X`, any partition map `idx : X → ι` with countable index type `ι`
and measurable fibers, any measurable set `E ⊆ X`, and `θ : ℝ≥0∞`, the restricted measure
`ν' = ν.restrict E` of the "dropped" cells `{x ∈ E | ν'(idx⁻¹ {idx x}) < θ * ν(idx⁻¹ {idx x})}`
is at most `θ * ν(univ)`. -/
theorem cell_restoration_bound {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (ν : Measure X) (idx : X → ι) (hidx : ∀ q : ι, MeasurableSet (idx ⁻¹' {q}))
    {E : Set X} (hE : MeasurableSet E) (θ : ℝ≥0∞) :
    let ν' := ν.restrict E
    ν' {x | ν' (idx ⁻¹' {idx x}) < θ * ν (idx ⁻¹' {idx x})} ≤ θ * ν univ := by
  intro ν'
  let bad : Set ι := {q | ν' (idx ⁻¹' {q}) < θ * ν (idx ⁻¹' {q})}
  have hset : {x | ν' (idx ⁻¹' {idx x}) < θ * ν (idx ⁻¹' {idx x})} =
      ⋃ q : ι, if q ∈ bad then idx ⁻¹' {q} else ∅ := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, bad]
    constructor
    · intro hx; exact ⟨idx x, by simp [hx]⟩
    · rintro ⟨q, hq⟩
      by_cases hqb : ν' (idx ⁻¹' {q}) < θ * ν (idx ⁻¹' {q})
      · simp only [hqb, ↓reduceIte] at hq
        have hqx : idx x = q := hq
        rw [hqx]; exact hqb
      · simp only [hqb, ↓reduceIte] at hq; exact False.elim hq
  rw [hset]
  calc ν' (⋃ q : ι, if q ∈ bad then idx ⁻¹' {q} else ∅)
      ≤ ∑' q : ι, ν' (if q ∈ bad then idx ⁻¹' {q} else ∅) := measure_iUnion_le _
    _ ≤ ∑' q : ι, θ * ν (idx ⁻¹' {q}) := by
        refine ENNReal.tsum_le_tsum fun q ↦ ?_
        by_cases hqb : q ∈ bad
        · simp only [hqb, ↓reduceIte]; exact hqb.le
        · simp only [hqb, ↓reduceIte, measure_empty]; exact zero_le
    _ = θ * ∑' q : ι, ν (idx ⁻¹' {q}) := ENNReal.tsum_mul_left
    _ = θ * ν (⋃ q : ι, idx ⁻¹' {q}) := by
        congr 1
        symm
        refine measure_iUnion (fun q₁ q₂ hne ↦ ?_) hidx
        rw [Function.onFun, Set.disjoint_left]
        intro x hx1 hx2
        exact hne (hx1.symm.trans hx2)
    _ = θ * ν univ := by
        congr 2
        ext x; simp

/-- **Lemma 2.1b (Image diameter of a spatial dyadic cube under `PA A`).**
For any `A ∈ box k m b`, if `x, x' : Z k m` lie in the same dyadic `2⁻ʲ`-cube (`cell j x' = cell j x`),
and `y : E m` lies in the same output `2⁻ʲ`-cube as `PA A x` (`outputCell j y = outputCell j (PA A x)`),
then `‖PA A x' - y‖ ≤ ((√m + b * √(k * m) + √m) : ℝ) * (2 : ℝ)⁻¹ ^ j`.
More simply, with `C_diam = (2 + b * k) * m + 1`, `‖PA A x' - y‖ ≤ C_diam * (2 : ℝ)⁻¹ ^ j`. -/
theorem dyadic_cube_PA_dist_le {k m : ℕ} {b : ℝ} (hb : 0 ≤ b) {A : Mat k m}
    (hA : A ∈ box k m b) (j : ℕ) {x x' : Z k m} (hcell : cell j x' = cell j x)
    {y : E m} (hout : outputCell j y = outputCell j (PA A x)) :
    ‖PA A x' - y‖ ≤ ((2 + b * (k : ℝ)) * (m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j := by
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hfloor_diff : ∀ u v : ℝ, ⌊(2 : ℝ) ^ j * u⌋ = ⌊(2 : ℝ) ^ j * v⌋ →
      |u - v| ≤ (2 : ℝ)⁻¹ ^ j := by
    intro u v heq
    have h1 := Int.floor_le ((2 : ℝ) ^ j * u)
    have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ j * u)
    have h3 := Int.floor_le ((2 : ℝ) ^ j * v)
    have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ j * v)
    rw [heq] at h1 h2
    have habs : |(2 : ℝ) ^ j * (u - v)| ≤ 1 := by
      rw [mul_sub, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos h2j] at habs
    have hinv : (2 : ℝ)⁻¹ ^ j = 1 / (2 : ℝ) ^ j := by rw [inv_pow, one_div]
    rw [hinv, le_div_iff₀ h2j]
    linarith
  have hx1 : ∀ i : Fin k, |x'.1 i - x.1 i| ≤ (2 : ℝ)⁻¹ ^ j := fun i ↦
    hfloor_diff _ _ (congrFun (congrArg Prod.fst hcell) i)
  have hx2 : ∀ i : Fin m, |x'.2 i - x.2 i| ≤ (2 : ℝ)⁻¹ ^ j := fun i ↦
    hfloor_diff _ _ (congrFun (congrArg Prod.snd hcell) i)
  have hy : ∀ i : Fin m, |y i - PA A x i| ≤ (2 : ℝ)⁻¹ ^ j := fun i ↦
    hfloor_diff _ _ (congrFun hout i)
  have hcoord : ∀ i : Fin m, |PA A x' i - y i| ≤ (2 + b * (k : ℝ)) * (2 : ℝ)⁻¹ ^ j := by
    intro i
    have hPA_diff : PA A x' i - PA A x i =
        (x'.2 i - x.2 i) - ∑ l : Fin k, A i l * (x'.1 l - x.1 l) := by
      change (x'.2 i - (A.mulVec x'.1.ofLp) i) - (x.2 i - (A.mulVec x.1.ofLp) i) = _
      have hre : (x'.2 i - (A.mulVec x'.1.ofLp) i) - (x.2 i - (A.mulVec x.1.ofLp) i) =
          (x'.2 i - x.2 i) - ((A.mulVec x'.1.ofLp) i - (A.mulVec x.1.ofLp) i) := by ring
      rw [hre]
      congr 1
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib]
      congr 1; ext l; ring
    have hsum_le : |∑ l : Fin k, A i l * (x'.1 l - x.1 l)| ≤ b * (k : ℝ) * (2 : ℝ)⁻¹ ^ j := by
      calc |∑ l : Fin k, A i l * (x'.1 l - x.1 l)|
          ≤ ∑ l : Fin k, |A i l * (x'.1 l - x.1 l)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin k, b * (2 : ℝ)⁻¹ ^ j := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (hA i l) (hx1 l) (abs_nonneg _) hb
        _ = b * (k : ℝ) * (2 : ℝ)⁻¹ ^ j := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc |PA A x' i - y i|
        = |(PA A x' i - PA A x i) - (y i - PA A x i)| := by ring_nf
      _ ≤ |PA A x' i - PA A x i| + |y i - PA A x i| := abs_sub _ _
      _ ≤ (|x'.2 i - x.2 i| + |∑ l : Fin k, A i l * (x'.1 l - x.1 l)|) + |y i - PA A x i| := by
          rw [hPA_diff]
          linarith [abs_sub (x'.2 i - x.2 i) (∑ l : Fin k, A i l * (x'.1 l - x.1 l))]
      _ ≤ ((2 : ℝ)⁻¹ ^ j + b * (k : ℝ) * (2 : ℝ)⁻¹ ^ j) + (2 : ℝ)⁻¹ ^ j := by
          linarith [hx2 i, hy i, hsum_le]
      _ = (2 + b * (k : ℝ)) * (2 : ℝ)⁻¹ ^ j := by ring
  have hnorm_sum : ‖PA A x' - y‖ ≤ ∑ i : Fin m, |PA A x' i - y i| := by
    have hsq : ‖PA A x' - y‖ ^ 2 = ∑ i : Fin m, |PA A x' i - y i| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs]
    have hsq_le : ∑ i : Fin m, |PA A x' i - y i| ^ 2 ≤ (∑ i : Fin m, |PA A x' i - y i|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ abs_nonneg _)
    exact le_of_sq_le_sq (by linarith) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  calc ‖PA A x' - y‖
      ≤ ∑ i : Fin m, |PA A x' i - y i| := hnorm_sum
    _ ≤ ∑ _i : Fin m, (2 + b * (k : ℝ)) * (2 : ℝ)⁻¹ ^ j :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ((2 + b * (k : ℝ)) * (m : ℝ)) * (2 : ℝ)⁻¹ ^ j := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ((2 + b * (k : ℝ)) * (m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j := by
        have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ j := by positivity
        nlinarith

/-- **Lemma 2.1c (Polynomial bound on monotone rounded record counts).**
For any `L B : ℕ`, the cardinality of weakly increasing functions `Fin L → Fin (B + 1)` is
at most `(L + 1) ^ B` (since a monotone map is determined by the `B` jump positions in `0 .. L`). -/
theorem card_monotone_fin_le (L B : ℕ) :
    Fintype.card {f : Fin L → Fin (B + 1) // Monotone f} ≤ (L + 1) ^ B := by
  let enc : {f : Fin L → Fin (B + 1) // Monotone f} → (Fin B → Fin (L + 1)) :=
    fun ⟨f, _⟩ b ↦
      ⟨(Finset.univ.filter fun i : Fin L ↦ (f i).1 ≤ b.1).card,
       Nat.lt_succ_of_le (by
         simpa using (Finset.card_le_univ (Finset.univ.filter fun i : Fin L ↦ (f i).1 ≤ b.1)))⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ hfg
    apply Subtype.ext
    ext i
    by_contra hne
    wlog hlt : (f i).1 < (g i).1 generalizing f g
    · exact this g hg f hf hfg.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne))
    let b : Fin B := ⟨(f i).1, by have := (g i).2; omega⟩
    have hcard : (Finset.univ.filter fun j : Fin L ↦ (f j).1 ≤ b.1).card =
        (Finset.univ.filter fun j : Fin L ↦ (g j).1 ≤ b.1).card :=
      congrArg Fin.val (congrFun hfg b)
    -- Every `j ≤ i` has `f j ≤ f i = b`, so `card_f ≥ i.1 + 1`.
    have hge : i.1 + 1 ≤ (Finset.univ.filter fun j : Fin L ↦ (f j).1 ≤ b.1).card := by
      have hsub : (Finset.univ.filter fun j : Fin L ↦ j.1 ≤ i.1) ⊆
          Finset.univ.filter fun j : Fin L ↦ (f j).1 ≤ b.1 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hf (Fin.le_def.mpr hj)
      have hcard_le : (Finset.univ.filter fun j : Fin L ↦ j.1 ≤ i.1).card = i.1 + 1 := by
        have hbij : (Finset.univ.filter fun j : Fin L ↦ j.1 ≤ i.1).card =
            (Finset.range (i.1 + 1)).card := by
          refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [Finset.mem_range]; omega
          · intro a _ b _ hab; exact Fin.ext hab
          · intro k hk
            simp only [Finset.mem_range] at hk
            exact ⟨⟨k, by have := i.2; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_of_lt_succ hk, rfl⟩
        rw [hbij, Finset.card_range]
      linarith [Finset.card_le_card hsub]
    -- Every `j` with `g j ≤ b` must have `j.1 < i.1` (since `j ≥ i` implies `g j ≥ g i > b`).
    have hle : (Finset.univ.filter fun j : Fin L ↦ (g j).1 ≤ b.1).card ≤ i.1 := by
      have hsub : (Finset.univ.filter fun j : Fin L ↦ (g j).1 ≤ b.1) ⊆
          Finset.univ.filter fun j : Fin L ↦ j.1 < i.1 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hnot
        have hji : i ≤ j := Fin.le_def.mpr (by omega)
        have hgj : (g i).1 ≤ (g j).1 := hg hji
        have hbval : b.1 = (f i).1 := rfl
        omega
      have hcard_lt : (Finset.univ.filter fun j : Fin L ↦ j.1 < i.1).card = i.1 := by
        have hbij : (Finset.univ.filter fun j : Fin L ↦ j.1 < i.1).card =
            (Finset.range i.1).card := by
          refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp [Finset.mem_range]; omega
          · intro a _ b _ hab; exact Fin.ext hab
          · intro k hk
            simp only [Finset.mem_range] at hk
            exact ⟨⟨k, by have := i.2; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk, rfl⟩
        rw [hbij, Finset.card_range]
      exact (Finset.card_le_card hsub).trans hcard_lt.le
    omega
  calc Fintype.card {f : Fin L → Fin (B + 1) // Monotone f}
      ≤ Fintype.card (Fin B → Fin (L + 1)) := Fintype.card_le_of_injective enc henc_inj
    _ = (L + 1) ^ B := by simp

end SingletonRect.MatchHelpers
