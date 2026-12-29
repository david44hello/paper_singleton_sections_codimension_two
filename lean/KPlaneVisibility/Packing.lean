-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.BoxTheorem
public import KPlaneVisibility.Transfer
public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.MeasureTheory.Geometric.CompactDimension

/-!
# From box dimension to packing dimension

Countable covers by sets of bounded upper box dimension.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-- The packing dimension of the statement agrees with the one of the library that is used here. -/
theorem packingDim_eq {n : ℕ} (A : Set (E n)) : packingDim A = Metric.packingDim A := by
  have hpack : ∀ (B : Set (E n)) (δ : ℝ) (N : ℕ) (x : Fin N → E n) (r : Fin N → ℝ),
      IsPacking B δ x r ↔ Metric.IsClosedBallPacking δ B x r := by
    intro B δ N x r
    exact ⟨fun h ↦ ⟨fun i ↦ (h.1 i).1, fun i ↦ (h.1 i).2, fun i j hij ↦ h.2 i j hij⟩,
      fun h ↦ ⟨fun i ↦ ⟨h.1 i, h.2.1 i⟩, fun i j hij ↦ h.2.2 hij⟩⟩
  have hpre : ∀ (s : ℝ) (B : Set (E n)), packingPre s B = MeasureTheory.packingPreMeasure s B := by
    intro s B
    simp only [packingPre, MeasureTheory.packingPreMeasure, MeasureTheory.packingPreMeasureAux, hpack]
  have hmeas : ∀ (s : ℝ) (B : Set (E n)),
      packingMeasure s B = MeasureTheory.packingOuterMeasure s B := by
    intro s B
    rw [MeasureTheory.packingOuterMeasure_apply]
    simp only [packingMeasure, hpre]
  simp only [packingDim, Metric.packingDim_def, hmeas]

private lemma glue_apply (z : Z k m) :
    glue k m z = WithLp.toLp 2 (Fin.append (fun i ↦ z.1 i) (fun i ↦ z.2 i)) := rfl

private lemma glue_symm_apply (x : E (k + m)) :
    (glue k m).symm x =
      (WithLp.toLp 2 fun i ↦ x (Fin.castAdd m i), WithLp.toLp 2 fun i ↦ x (Fin.natAdd k i)) := by
  apply (glue k m).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, glue_apply]
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

private lemma norm_glue_symm_le (x : E (k + m)) : ‖(glue k m).symm x‖ ≤ ‖x‖ := by
  rw [Prod.norm_def]
  have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h ↦ by
    nlinarith
  have hsum : ‖x‖ ^ 2 =
      (∑ i : Fin k, ‖x (Fin.castAdd m i)‖ ^ 2) + (∑ i : Fin m, ‖x (Fin.natAdd k i)‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Fin.sum_univ_add (fun j : Fin (k + m) ↦ ‖x j‖ ^ 2)
  have h1 : ‖((glue k m).symm x).1‖ ≤ ‖x‖ := by
    apply hsq _ _ (norm_nonneg _) (norm_nonneg _)
    have h1sq : ‖((glue k m).symm x).1‖ ^ 2 = ∑ i : Fin k, ‖x (Fin.castAdd m i)‖ ^ 2 := by
      rw [glue_symm_apply, EuclideanSpace.norm_sq_eq]
    rw [h1sq, hsum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : ‖((glue k m).symm x).2‖ ≤ ‖x‖ := by
    apply hsq _ _ (norm_nonneg _) (norm_nonneg _)
    have h2sq : ‖((glue k m).symm x).2‖ ^ 2 = ∑ i : Fin m, ‖x (Fin.natAdd k i)‖ ^ 2 := by
      rw [glue_symm_apply, EuclideanSpace.norm_sq_eq]
    rw [h2sq, hsum]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact max_le h1 h2

private lemma lipschitzWith_glue_symm : LipschitzWith 1 (glue k m).symm := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_glue_symm_le (x - y)

private lemma floor_mem_triple {u v : ℝ} (h : |u - v| ≤ 1) :
    ⌊u⌋ ∈ ({⌊v⌋ - 1, ⌊v⌋, ⌊v⌋ + 1} : Finset ℤ) := by
  have h1 : ⌊v⌋ - 1 ≤ ⌊u⌋ := by
    rw [Int.le_floor]
    have := Int.floor_le v
    have := (abs_le.mp h).1
    push_cast
    linarith
  have h2 : ⌊u⌋ < ⌊v⌋ + 2 := by
    rw [Int.floor_lt]
    have := Int.lt_floor_add_one v
    have := (abs_le.mp h).2
    push_cast
    linarith
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma card_triple_le (a : ℤ) : ({a - 1, a, a + 1} : Finset ℤ).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

private noncomputable def ballCells (j : ℕ) (c : E (k + m)) :
    Finset ((Fin k → ℤ) × (Fin m → ℤ)) :=
  let z₀ := (glue k m).symm c
  (Fintype.piFinset fun i : Fin k ↦
      ({⌊(2 : ℝ) ^ j * z₀.1 i⌋ - 1, ⌊(2 : ℝ) ^ j * z₀.1 i⌋,
        ⌊(2 : ℝ) ^ j * z₀.1 i⌋ + 1} : Finset ℤ)) ×ˢ
  (Fintype.piFinset fun i : Fin m ↦
      ({⌊(2 : ℝ) ^ j * z₀.2 i⌋ - 1, ⌊(2 : ℝ) ^ j * z₀.2 i⌋,
        ⌊(2 : ℝ) ^ j * z₀.2 i⌋ + 1} : Finset ℤ))

private lemma card_ballCells_le (j : ℕ) (c : E (k + m)) :
    (ballCells (k := k) (m := m) j c).card ≤ 3 ^ (k + m) := by
  dsimp only [ballCells]
  rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, pow_add]
  refine Nat.mul_le_mul ?_ ?_
  · calc ∏ i : Fin k, ({⌊(2 : ℝ) ^ j * ((glue k m).symm c).1 i⌋ - 1,
          ⌊(2 : ℝ) ^ j * ((glue k m).symm c).1 i⌋,
          ⌊(2 : ℝ) ^ j * ((glue k m).symm c).1 i⌋ + 1} : Finset ℤ).card
        ≤ ∏ _i : Fin k, 3 := Finset.prod_le_prod' fun i _ ↦ card_triple_le _
      _ = 3 ^ k := by simp
  · calc ∏ i : Fin m, ({⌊(2 : ℝ) ^ j * ((glue k m).symm c).2 i⌋ - 1,
          ⌊(2 : ℝ) ^ j * ((glue k m).symm c).2 i⌋,
          ⌊(2 : ℝ) ^ j * ((glue k m).symm c).2 i⌋ + 1} : Finset ℤ).card
        ≤ ∏ _i : Fin m, 3 := Finset.prod_le_prod' fun i _ ↦ card_triple_le _
      _ = 3 ^ m := by simp

private lemma cell_mem_ballCells {j : ℕ} {c : E (k + m)} {z : Z k m}
    (hz : glue k m z ∈ Metric.closedBall c ((2 : ℝ)⁻¹ ^ j)) :
    cell j z ∈ ballCells j c := by
  have hdist : dist z ((glue k m).symm c) ≤ (2 : ℝ)⁻¹ ^ j := by
    have h1 := lipschitzWith_glue_symm.dist_le_mul (glue k m z) c
    rw [ContinuousLinearEquiv.symm_apply_apply, NNReal.coe_one, one_mul] at h1
    exact h1.trans (Metric.mem_closedBall.mp hz)
  rw [Prod.dist_eq] at hdist
  have h1 : dist z.1 ((glue k m).symm c).1 ≤ (2 : ℝ)⁻¹ ^ j := (le_max_left _ _).trans hdist
  have h2 : dist z.2 ((glue k m).symm c).2 ≤ (2 : ℝ)⁻¹ ^ j := (le_max_right _ _).trans hdist
  rw [dist_eq_norm] at h1 h2
  dsimp only [ballCells, cell]
  rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
  refine ⟨fun i ↦ floor_mem_triple ?_, fun i ↦ floor_mem_triple ?_⟩
  · have hcoord : |z.1 i - ((glue k m).symm c).1 i| ≤ (2 : ℝ)⁻¹ ^ j := by
      have hi : ‖(z.1 - ((glue k m).symm c).1) i‖ ≤ ‖z.1 - ((glue k m).symm c).1‖ :=
        PiLp.norm_apply_le _ i
      simpa [Real.norm_eq_abs] using hi.trans h1
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
    calc (2 : ℝ) ^ j * |z.1 i - ((glue k m).symm c).1 i|
        ≤ (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j := by gcongr
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  · have hcoord : |z.2 i - ((glue k m).symm c).2 i| ≤ (2 : ℝ)⁻¹ ^ j := by
      have hi : ‖(z.2 - ((glue k m).symm c).2) i‖ ≤ ‖z.2 - ((glue k m).symm c).2‖ :=
        PiLp.norm_apply_le _ i
      simpa [Real.norm_eq_abs] using hi.trans h2
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
    calc (2 : ℝ) ^ j * |z.2 i - ((glue k m).symm c).2 i|
        ≤ (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j := by gcongr
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]

private lemma cell_image_le_of_closedBall_cover {F : Set (E (k + m))} {j : ℕ}
    {s : Finset (E (k + m))} (hcov : F ⊆ ⋃ c ∈ s, Metric.closedBall c ((2 : ℝ)⁻¹ ^ j)) :
    (cell j '' (glue k m ⁻¹' F)).Finite ∧
      ((cell j '' (glue k m ⁻¹' F)).ncard : ℝ) ≤ (s.card : ℝ) * (3 : ℝ) ^ (k + m) := by
  let U : Finset ((Fin k → ℤ) × (Fin m → ℤ)) := s.biUnion (ballCells j)
  have hsub : cell j '' (glue k m ⁻¹' F) ⊆ (U : Set _) := by
    rintro _ ⟨z, hz, rfl⟩
    have hmem : glue k m z ∈ ⋃ c ∈ s, Metric.closedBall c ((2 : ℝ)⁻¹ ^ j) := hcov hz
    simp only [mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨c, hc, hball⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c, hc, cell_mem_ballCells hball⟩)
  refine ⟨U.finite_toSet.subset hsub, ?_⟩
  have hcard : (cell j '' (glue k m ⁻¹' F)).ncard ≤ s.card * 3 ^ (k + m) := by
    calc (cell j '' (glue k m ⁻¹' F)).ncard
        ≤ (U : Set _).ncard := Set.ncard_le_ncard hsub U.finite_toSet
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ ∑ c ∈ s, (ballCells (k := k) (m := m) j c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ s, 3 ^ (k + m) := Finset.sum_le_sum fun c _ ↦ card_ballCells_le j c
      _ = s.card * 3 ^ (k + m) := by simp
  exact_mod_cast hcard

private lemma cell_image_finite_of_isCompact {F : Set (E (k + m))} (hF : IsCompact F) (j : ℕ) :
    (cell j '' (glue k m ⁻¹' F)).Finite := by
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
  have hcov : F ⊆ ⋃ c ∈ F, Metric.ball c ((2 : ℝ)⁻¹ ^ j) := fun x hx ↦
    mem_biUnion hx (Metric.mem_ball_self hpos)
  rcases hF.elim_finite_subcover_image (fun c _ ↦ Metric.isOpen_ball) hcov with
    ⟨t, _, htfin, htcov⟩
  refine (cell_image_le_of_closedBall_cover (s := htfin.toFinset) ?_).1
  intro x hx
  rcases mem_iUnion₂.mp (htcov hx) with ⟨c, hc, hball⟩
  exact mem_iUnion₂.mpr ⟨c, htfin.mem_toFinset.mpr hc, Metric.ball_subset_closedBall hball⟩

private lemma closure_subset_biUnion_closedBall {A : Set (E (k + m))} {s : Finset (E (k + m))}
    {r : ℝ} (h : A ⊆ ⋃ c ∈ s, Metric.closedBall c r) :
    closure A ⊆ ⋃ c ∈ s, Metric.closedBall c r :=
  closure_minimal h (by simpa using s.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall)

private lemma boxCount_of_closedBall_cover {F : Set (E (k + m))} (hF : IsCompact F)
    {D : ℝ} (hD0 : 0 ≤ D) {C : ℝ} {j₀ : ℕ}
    (hcov : ∀ j : ℕ, j₀ ≤ j → ∃ s : Finset (E (k + m)),
      F ⊆ ⋃ c ∈ s, Metric.closedBall c ((2 : ℝ)⁻¹ ^ j) ∧
      (s.card : ℝ) ≤ C * (2 : ℝ) ^ ((j : ℝ) * D)) :
    BoxCount (glue k m ⁻¹' F) D := by
  let C₁ : ℝ := ∑ j ∈ Finset.range j₀, ((cell j '' (glue k m ⁻¹' F)).ncard : ℝ)
  refine ⟨max C₁ (C * (3 : ℝ) ^ (k + m)), fun j ↦ ?_⟩
  refine ⟨cell_image_finite_of_isCompact hF j, ?_⟩
  by_cases hj : j₀ ≤ j
  · rcases hcov j hj with ⟨s, hs, hscard⟩
    have hle := (cell_image_le_of_closedBall_cover hs).2
    calc ((cell j '' (glue k m ⁻¹' F)).ncard : ℝ)
        ≤ (s.card : ℝ) * (3 : ℝ) ^ (k + m) := hle
      _ ≤ (C * (2 : ℝ) ^ ((j : ℝ) * D)) * (3 : ℝ) ^ (k + m) := by gcongr
      _ = (C * (3 : ℝ) ^ (k + m)) * (2 : ℝ) ^ ((j : ℝ) * D) := by ring
      _ ≤ max C₁ (C * (3 : ℝ) ^ (k + m)) * (2 : ℝ) ^ ((j : ℝ) * D) := by
          gcongr
          exact le_max_right _ _
  · have hjlt : j ∈ Finset.range j₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hj)
    have hle : ((cell j '' (glue k m ⁻¹' F)).ncard : ℝ) ≤ C₁ :=
      Finset.single_le_sum (f := fun i ↦ ((cell i '' (glue k m ⁻¹' F)).ncard : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) hjlt
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * D) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg j) hD0)
    have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    calc ((cell j '' (glue k m ⁻¹' F)).ncard : ℝ)
        ≤ C₁ := hle
      _ ≤ max C₁ (C * (3 : ℝ) ^ (k + m)) := le_max_left _ _
      _ = max C₁ (C * (3 : ℝ) ^ (k + m)) * 1 := (mul_one _).symm
      _ ≤ max C₁ (C * (3 : ℝ) ^ (k + m)) * (2 : ℝ) ^ ((j : ℝ) * D) :=
          mul_le_mul_of_nonneg_left hpow (hC₁.trans (le_max_left _ _))

private lemma sing_subset (A : Mat k m) (K : Set (Z k m)) : sing A K ⊆ K :=
  fun _ hz ↦ hz.1

private lemma sing_subset_iUnion {A : Mat k m} {K : Set (Z k m)} {F : ℕ → Set (Z k m)}
    (hsub : ∀ n, F n ⊆ K) (hcov : K ⊆ ⋃ n, F n) :
    sing A K ⊆ ⋃ n, sing A (F n) := by
  intro z hz
  rcases mem_iUnion.mp (hcov hz.1) with ⟨n, hzn⟩
  exact mem_iUnion.mpr ⟨n, hzn, fun w hw hPA ↦ hz.2 w (hsub n hw) hPA⟩

private lemma le_add_div_two_of_le {a b : ℝ≥0∞} (h : b ≤ a) : b ≤ (a + b) / 2 := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_two]
  exact add_le_add h le_rfl

private lemma dimH_preimage_glue_le_packingDim {K : Set (E (k + m))} (hK : IsCompact K) :
    dimH (glue k m ⁻¹' K) ≤ Metric.packingDim K := by
  have heq : glue k m ⁻¹' K = (glue k m).symm '' K := by
    ext z; constructor
    · intro hz; exact ⟨glue k m z, hz, (glue k m).symm_apply_apply z⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  rw [heq]
  refine (lipschitzWith_glue_symm.dimH_image_le K).trans ?_
  exact Metric.dimH_le_packingDim K

private lemma exists_cover_upperBoxDim_lt {K : Set (E (k + m))} {D : ℝ}
    (hpD : Metric.packingDim K < ENNReal.ofReal D) :
    ∃ A : ℕ → Set (E (k + m)), K ⊆ ⋃ n, A n ∧
      ∀ n, Metric.upperBoxDim (A n) < ENNReal.ofReal D := by
  simp only [Metric.packingDim_eq_iInf_iSup_upperBoxDim, iInf_lt_iff] at hpD
  obtain ⟨A, hcov, hsup⟩ := hpD
  exact ⟨A, hcov, fun n ↦ (le_iSup (fun i ↦ Metric.upperBoxDim (A i)) n).trans_lt hsup⟩

private lemma coe_inv_two_pow_nnreal (j : ℕ) :
    ((((2 : ℝ≥0)⁻¹) ^ j : ℝ≥0) : ℝ) = (2 : ℝ)⁻¹ ^ j := by
  simp

private lemma inv_two_pow_inv_rpow (j : ℕ) (d : ℝ) :
    (((2 : ℝ)⁻¹ ^ j)⁻¹) ^ d = (2 : ℝ) ^ ((j : ℝ) * d) := by
  rw [inv_pow, inv_inv, ← Real.rpow_natCast (2 : ℝ) j,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

private lemma dist_le_of_edist_le_nnreal {x c : E (k + m)} {r : ℝ≥0}
    (h : edist x c ≤ (r : ℝ≥0∞)) : dist x c ≤ (r : ℝ) := by
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
  exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg r)).mp h

private lemma enat_lt_of_toENNReal_le {x : ℕ∞} {B : ℝ≥0} {N : ℕ}
    (hx : (x : ℝ≥0∞) ≤ (B : ℝ≥0∞)) (hB : B < ((N + 1 : ℕ) : ℝ≥0)) :
    x < ((N + 1 : ℕ) : ℕ∞) := by
  by_cases htop : x = ⊤
  · exfalso
    rw [htop] at hx
    have htop' : ((⊤ : ℕ∞) : ℝ≥0∞) = ⊤ := by simp
    rw [htop'] at hx
    exact not_le_of_gt ENNReal.coe_lt_top hx
  · set n : ℕ := x.toNat
    have hxn : (n : ℕ∞) = x := ENat.coe_toNat htop
    rw [← hxn] at hx ⊢
    have h1 : ((n : ℝ≥0) : ℝ≥0∞) ≤ (B : ℝ≥0∞) := by simpa using hx
    have h2 : (n : ℝ≥0) < ((N + 1 : ℕ) : ℝ≥0) := (ENNReal.coe_le_coe.mp h1).trans_lt hB
    have h3 : (n : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      simpa only [NNReal.coe_natCast] using NNReal.coe_lt_coe.mpr h2
    have h4 : n < N + 1 := Nat.cast_lt.mp h3
    exact_mod_cast h4

private lemma card_le_of_enat_lt_succ {n N : ℕ} (h : (n : ℕ∞) < ((N + 1 : ℕ) : ℕ∞)) :
    n ≤ N := by
  have h1 : n < N + 1 := by exact_mod_cast h
  omega

private lemma toFinset_of_encard_lt_succ {t : Set (E (k + m))} {N : ℕ}
    (h : t.encard < ((N + 1 : ℕ) : ℕ∞)) :
    ∃ s : Finset (E (k + m)), (s : Set (E (k + m))) = t ∧ s.card ≤ N := by
  have hne : t.encard ≠ ⊤ := ne_top_of_lt h
  have hfin : t.Finite := Set.encard_ne_top_iff.mp hne
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  have hcard_eq : (hfin.toFinset.card : ℕ∞) = t.encard := by
    have h1 : hfin.toFinset.card = t.ncard := by
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    rw [h1]
    exact ENat.coe_toNat hne
  rw [← hcard_eq] at h
  exact card_le_of_enat_lt_succ h

private lemma cover_of_coveringNumber_lt {S : Set (E (k + m))} {ε : ℝ≥0} {N : ℕ}
    (hlt : Metric.coveringNumber ε S < ((N + 1 : ℕ) : ℕ∞)) :
    ∃ s : Finset (E (k + m)),
      S ⊆ ⋃ c ∈ s, Metric.closedBall c (ε : ℝ) ∧ s.card ≤ N := by
  simp only [Metric.coveringNumber, iInf_lt_iff] at hlt
  obtain ⟨t, -, hcov, hcard⟩ := hlt
  obtain ⟨s, rfl, hscard⟩ := toFinset_of_encard_lt_succ hcard
  refine ⟨s, fun x hx ↦ ?_, hscard⟩
  obtain ⟨c, hc, hd⟩ := hcov hx
  exact mem_iUnion₂.mpr ⟨c, hc, Metric.mem_closedBall.mpr (dist_le_of_edist_le_nnreal hd)⟩

private lemma exists_closedBall_cover_of_upperBoxDim_lt {S : Set (E (k + m))} {D : ℝ}
    (_hD0 : 0 ≤ D) (hS : Metric.upperBoxDim S < ENNReal.ofReal D) :
    ∃ (C : ℝ) (j₀ : ℕ), ∀ j : ℕ, j₀ ≤ j →
      ∃ s : Finset (E (k + m)),
        S ⊆ ⋃ c ∈ s, Metric.closedBall c ((2 : ℝ)⁻¹ ^ j) ∧
        (s.card : ℝ) ≤ C * (2 : ℝ) ^ ((j : ℝ) * D) := by
  have hle_of_nnreal : ∀ d : ℝ≥0, (d : ℝ≥0∞) < ENNReal.ofReal D → (d : ℝ) ≤ D := by
    intro d hd
    by_contra h
    push_neg at h
    have h1 : ENNReal.ofReal D ≤ ENNReal.ofReal (d : ℝ) := ENNReal.ofReal_le_ofReal h.le
    rw [ENNReal.ofReal_coe_nnreal] at h1
    exact not_le_of_gt hd h1
  unfold Metric.upperBoxDim at hS
  simp only [iInf_lt_iff] at hS
  rcases hS with ⟨D', ⟨C, hbox⟩, hlt⟩
  have hD'D : (D' : ℝ) ≤ D := hle_of_nnreal D' hlt
  refine ⟨(C : ℝ), 0, fun j _ ↦ ?_⟩
  have h2 : (0 : ℝ≥0) < 2 := by exact_mod_cast (by norm_num : (0 : ℝ) < 2)
  let ε : ℝ≥0 := ((2 : ℝ≥0)⁻¹) ^ j
  have hε0 : 0 < ε := pow_pos (inv_pos.mpr h2) j
  have hε1 : ε ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    simpa [ε, coe_inv_two_pow_nnreal] using
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) :
        (2 : ℝ)⁻¹ ^ j ≤ 1)
  have hcov_num := hbox.2 hε0 hε1
  let B : ℝ≥0 := C * ε⁻¹ ^ (D' : ℝ)
  have hB_coe : (B : ℝ) = (C : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (D' : ℝ)) := by
    dsimp only [B, ε]
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, coe_inv_two_pow_nnreal,
      inv_two_pow_inv_rpow]
  let N : ℕ := ⌊(B : ℝ)⌋₊
  have hB_lt : B < ((N + 1 : ℕ) : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (B : ℝ)
  have hlt_cov : Metric.coveringNumber ε S < ((N + 1 : ℕ) : ℕ∞) :=
    enat_lt_of_toENNReal_le hcov_num hB_lt
  rcases cover_of_coveringNumber_lt hlt_cov with ⟨s, hscov, hscard⟩
  refine ⟨s, by simpa only [ε, coe_inv_two_pow_nnreal] using hscov, ?_⟩
  calc (s.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hscard
    _ ≤ (B : ℝ) := Nat.floor_le (NNReal.coe_nonneg B)
    _ = (C : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (D' : ℝ)) := hB_coe
    _ ≤ (C : ℝ) * (2 : ℝ) ^ ((j : ℝ) * D) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hD'D (Nat.cast_nonneg j)))
          (NNReal.coe_nonneg C)

private lemma exists_cover_closedBall_scaling {K : Set (E (k + m))} (hK : IsCompact K) {D : ℝ}
    (hD0 : 0 ≤ D) (hpD : Metric.packingDim K < ENNReal.ofReal D) :
    ∃ A : ℕ → Set (E (k + m)), K ⊆ ⋃ n, A n ∧
      ∀ n, ∃ (C : ℝ) (j₀ : ℕ), ∀ j : ℕ, j₀ ≤ j →
        ∃ s : Finset (E (k + m)),
          A n ⊆ ⋃ c ∈ s, Metric.closedBall c ((2 : ℝ)⁻¹ ^ j) ∧
          (s.card : ℝ) ≤ C * (2 : ℝ) ^ ((j : ℝ) * D) := by
  rcases exists_cover_upperBoxDim_lt hpD with ⟨A, hcov, hbox⟩
  exact ⟨A, hcov, fun n ↦ exists_closedBall_cover_of_upperBoxDim_lt hD0 (hbox n)⟩

/-- Theorem 1.2 in graph coordinates. -/
theorem packing_chart (hk : 1 ≤ k) (hm : 1 ≤ m) {K : Set (E (k + m))} (hK : IsCompact K) :
    ∀ᵐ A : Mat k m, dimH (sing A (glue k m ⁻¹' K)) ≤ ((m : ℝ≥0∞) + Metric.packingDim K) / 2 := by
  set p := Metric.packingDim K
  by_cases htop : p = ⊤
  · refine Filter.Eventually.of_forall fun A ↦ ?_
    have htop_add : (m : ℝ≥0∞) + p = ⊤ := by
      rw [htop]
      exact eq_top_iff.mpr (by simpa using add_le_add_right (zero_le (m : ℝ≥0∞)) (⊤ : ℝ≥0∞))
    have htop' : ((m : ℝ≥0∞) + p) / 2 = ⊤ := by
      rw [htop_add, ENNReal.div_eq_top]
      exact Or.inr ⟨rfl, by simp⟩
    rw [htop']
    exact le_top
  by_cases hpm : p ≤ (m : ℝ≥0∞)
  · refine Filter.Eventually.of_forall fun A ↦ ?_
    calc dimH (sing A (glue k m ⁻¹' K))
        ≤ dimH (glue k m ⁻¹' K) := dimH_mono (sing_subset A _)
      _ ≤ p := dimH_preimage_glue_le_packingDim hK
      _ ≤ ((m : ℝ≥0∞) + p) / 2 := le_add_div_two_of_le hpm
  · have hmpr : (m : ℝ) < p.toReal := by
      by_contra h
      push_neg at h
      apply hpm
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast m]
      exact ENNReal.ofReal_le_ofReal h
    have hstep : ∀ D : ℝ, (m : ℝ) < D → p < ENNReal.ofReal D →
        ∀ᵐ A : Mat k m, dimH (sing A (glue k m ⁻¹' K)) ≤ ENNReal.ofReal ((m + D) / 2) := by
      intro D hDm hpD
      have hD0 : 0 ≤ D := le_trans (Nat.cast_nonneg m) hDm.le
      rcases exists_cover_closedBall_scaling hK hD0 hpD with ⟨A_seq, hcov, hscale⟩
      let F : ℕ → Set (E (k + m)) := fun n ↦ closure (A_seq n) ∩ K
      have hF_comp : ∀ n, IsCompact (F n) := fun n ↦
        hK.of_isClosed_subset (isClosed_closure.inter hK.isClosed) inter_subset_right
      have hF_sub : ∀ n, F n ⊆ K := fun n ↦ inter_subset_right
      have hF_cov : K ⊆ ⋃ n, F n := by
        intro x hx
        rcases mem_iUnion.mp (hcov hx) with ⟨n, hxn⟩
        exact mem_iUnion.mpr ⟨n, subset_closure hxn, hx⟩
      have hF_box : ∀ n, BoxCount (glue k m ⁻¹' F n) D := by
        intro n
        rcases hscale n with ⟨C, j₀, hC⟩
        refine boxCount_of_closedBall_cover (hF_comp n) hD0 (C := C) (j₀ := j₀) fun j hj ↦ ?_
        rcases hC j hj with ⟨s, hs, hscard⟩
        exact ⟨s, inter_subset_left.trans (closure_subset_biUnion_closedBall hs), hscard⟩
      have hpre : ∀ n, IsCompact (glue k m ⁻¹' F n) := fun n ↦ by
        have heq : glue k m ⁻¹' F n = (glue k m).symm '' F n := by
          ext z; constructor
          · intro hz; exact ⟨glue k m z, hz, (glue k m).symm_apply_apply z⟩
          · rintro ⟨x, hx, rfl⟩; simpa using hx
        rw [heq]
        exact (hF_comp n).image (glue k m).symm.continuous
      have hae_all : ∀ n, ∀ᵐ A : Mat k m,
          dimH (sing A (glue k m ⁻¹' F n)) ≤ ENNReal.ofReal ((m + D) / 2) := fun n ↦
        box_theorem hk hm (hpre n) hDm (hF_box n)
      filter_upwards [ae_all_iff.mpr hae_all] with A hA
      have hsing_sub : sing A (glue k m ⁻¹' K) ⊆ ⋃ n, sing A (glue k m ⁻¹' F n) :=
        sing_subset_iUnion (fun n ↦ preimage_mono (hF_sub n))
          (by rw [← preimage_iUnion]; exact preimage_mono hF_cov)
      calc dimH (sing A (glue k m ⁻¹' K))
          ≤ dimH (⋃ n, sing A (glue k m ⁻¹' F n)) := dimH_mono hsing_sub
        _ = ⨆ n, dimH (sing A (glue k m ⁻¹' F n)) := dimH_iUnion _
        _ ≤ ENNReal.ofReal ((m + D) / 2) := iSup_le hA
    have hae_seq : ∀ n : ℕ, ∀ᵐ A : Mat k m,
        dimH (sing A (glue k m ⁻¹' K)) ≤
          ENNReal.ofReal (((m : ℝ) + (p.toReal + 1 / ((n : ℝ) + 1))) / 2) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hp0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
      refine hstep (p.toReal + 1 / ((n : ℝ) + 1)) (by linarith) ?_
      calc p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal htop).symm
        _ < ENNReal.ofReal (p.toReal + 1 / ((n : ℝ) + 1)) :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    filter_upwards [ae_all_iff.mpr hae_seq] with A hA
    have hlim : Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal (((m : ℝ) + (p.toReal + 1 / ((n : ℝ) + 1))) / 2))
        atTop (𝓝 (ENNReal.ofReal (((m : ℝ) + p.toReal) / 2))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using
        ((tendsto_const_nhds.add (tendsto_const_nhds.add h0)).div_const (2 : ℝ))
    have hle : dimH (sing A (glue k m ⁻¹' K)) ≤ ENNReal.ofReal (((m : ℝ) + p.toReal) / 2) :=
      ge_of_tendsto hlim (Filter.Eventually.of_forall hA)
    refine hle.trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_add (Nat.cast_nonneg m) ENNReal.toReal_nonneg,
      ENNReal.ofReal_natCast, ENNReal.ofReal_toReal htop]
    simp

end KPlane
