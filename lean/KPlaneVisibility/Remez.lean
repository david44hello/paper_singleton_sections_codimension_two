-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Chart

/-!
# A polynomial inequality on balls

A polynomial is controlled on a ball by its values on a subset of positive measure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace KPlane

variable {k m : ℕ}

private lemma poly_natDegree_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ d) : (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma poly_natDegree_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_left ih _)

private noncomputable def lagrangeBasis {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : Polynomial ℝ :=
  ∏ j ∈ Finset.univ.erase i, Polynomial.C (v i - v j)⁻¹ * (Polynomial.X - Polynomial.C (v j))

private lemma lagrangeBasis_eval_self {n : ℕ} {v : Fin n → ℝ} (hv : Function.Injective v)
    (i : Fin n) : (lagrangeBasis v i).eval (v i) = 1 := by
  unfold lagrangeBasis
  change (Polynomial.evalRingHom (v i)) _ = 1
  rw [map_prod]
  apply Finset.prod_eq_one
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hne : v i - v j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hji (hv h).symm)
  simp [inv_mul_cancel₀ hne]

private lemma lagrangeBasis_eval_of_ne {n : ℕ} (v : Fin n → ℝ) {i j : Fin n} (hij : j ≠ i) :
    (lagrangeBasis v i).eval (v j) = 0 := by
  unfold lagrangeBasis
  change (Polynomial.evalRingHom (v j)) _ = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
  simp

private lemma lagrangeBasis_natDegree_le {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (lagrangeBasis v i).natDegree ≤ n := by
  unfold lagrangeBasis
  refine (poly_natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ Finset.univ.erase i,
        (Polynomial.C (v i - v j)⁻¹ * (Polynomial.X - Polynomial.C (v j))).natDegree
      ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
        apply Finset.sum_le_sum
        intro j _
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X_le])
    _ = n := by simp

private lemma eq_lagrange_sum {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : Function.Injective v)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ n) :
    p = ∑ i : Fin (n + 1), Polynomial.C (p.eval (v i)) * lagrangeBasis v i := by
  set r := p - ∑ i : Fin (n + 1), Polynomial.C (p.eval (v i)) * lagrangeBasis v i
  have hr_deg : r.natDegree ≤ n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hp ?_)
    apply poly_natDegree_sum_le
    intro i _
    exact (Polynomial.natDegree_mul_le).trans
      (by rw [Polynomial.natDegree_C, zero_add]; exact lagrangeBasis_natDegree_le v i)
  have hr_eval : ∀ j : Fin (n + 1), r.eval (v j) = 0 := by
    intro j
    have hsum : (∑ i : Fin (n + 1), Polynomial.C (p.eval (v i)) * lagrangeBasis v i).eval (v j) =
        p.eval (v j) := by
      change (Polynomial.evalRingHom (v j)) _ = _
      rw [map_sum, Finset.sum_eq_single j]
      · simp [lagrangeBasis_eval_self hv]
      · intro i _ hij
        simp [lagrangeBasis_eval_of_ne v hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simp [r, hsum]
  have hr0 : r = 0 := by
    by_contra hne
    have hsub : Finset.image v Finset.univ ⊆ r.roots.toFinset := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hr_eval j
    have hcard : n + 1 ≤ r.natDegree := by
      calc n + 1 = (Finset.univ : Finset (Fin (n + 1))).card := by simp
        _ = (Finset.image v Finset.univ).card := (Finset.card_image_of_injective _ hv).symm
        _ ≤ r.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ r.roots.card := Multiset.toFinset_card_le _
        _ ≤ r.natDegree := Polynomial.card_roots' r
    omega
  exact sub_eq_zero.mp hr0

private lemma mvPoly_aeval_poly_eval {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (g : Fin m → Polynomial ℝ) (t : ℝ) :
    (MvPolynomial.aeval g P).eval t = MvPolynomial.eval (fun i ↦ (g i).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private lemma mvPoly_aeval_poly_natDegree {m d : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (g : Fin m → Polynomial ℝ) (hg : ∀ i, (g i).natDegree ≤ d) :
    (MvPolynomial.aeval g P).natDegree ≤ d * P.totalDegree := by
  have hsum : MvPolynomial.aeval g P =
      ∑ s ∈ P.support, MvPolynomial.aeval g (MvPolynomial.monomial s (P.coeff s)) := by
    rw [← map_sum, ← P.as_sum]
  rw [hsum]
  apply poly_natDegree_sum_le
  intro s hs
  rw [MvPolynomial.aeval_monomial]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hC : ∀ c : ℝ, (algebraMap ℝ (Polynomial ℝ) c).natDegree = 0 := by
    intro c
    rw [← Polynomial.C_eq_algebraMap]
    simp
  rw [hC, zero_add]
  unfold Finsupp.prod
  refine (poly_natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ s.support, ((g i) ^ (s i)).natDegree
      ≤ ∑ i ∈ s.support, s i * (g i).natDegree :=
        Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
    _ ≤ ∑ i ∈ s.support, s i * d :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hg i)
    _ = d * s.sum (fun _ e ↦ e) := by
        unfold Finsupp.sum
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ d * P.totalDegree :=
        Nat.mul_le_mul_left _ (Finset.le_sup (f := fun s : Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e) hs)

private lemma finset_prod_abs_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ i ∈ s, |f i| ≤ c) :
    ∏ i ∈ s, |f i| ≤ c ^ s.card := by
  classical
  rw [← Finset.prod_const]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hc

private lemma poly_remez_1d (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Polynomial ℝ), p.natDegree ≤ q →
        ∀ (A : Set ℝ), MeasurableSet A → A ⊆ Icc (0 : ℝ) 2 →
          ∀ δ : ℝ, 0 < δ → δ ≤ volume.real A →
            ∀ b : ℝ, (∀ t ∈ A, |p.eval t| ≤ b) →
              |p.eval 0| ≤ C * δ ^ (-(q : ℝ)) * b := by
  classical
  refine ⟨(q + 1 : ℝ) * (4 * (q + 1 : ℝ)) ^ q, by positivity, ?_⟩
  intro p hp A _hAm hAsub δ hδ hvol b hb
  have hA_pos : 0 < volume.real A := lt_of_lt_of_le hδ hvol
  have hA_ne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hA_pos
  have hb0 : 0 ≤ b := by
    rcases hA_ne with ⟨t₀, ht₀⟩
    exact le_trans (abs_nonneg _) (hb t₀ ht₀)
  set h : ℝ := δ / (2 * (q + 1 : ℝ))
  have hh : 0 < h := by positivity
  set K : ℕ := Nat.floor (2 / h) + 1
  set I_hit : Finset ℕ :=
    (Finset.range K).filter (fun k ↦ (A ∩ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)).Nonempty)
  have hcover : A ⊆ ⋃ k ∈ I_hit, Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) := by
    intro t ht
    have ht2 := hAsub ht
    set k : ℕ := Nat.floor (t / h)
    have hk_lt : k < K := by
      have hle : k ≤ Nat.floor (2 / h) := Nat.floor_mono (div_le_div_of_nonneg_right ht2.2 hh.le)
      omega
    have htk : t ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) := by
      constructor
      · exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht2.1 hh.le))
      · exact (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
    have hk_mem : k ∈ I_hit :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, ⟨t, ht, htk⟩⟩
    exact Set.mem_biUnion hk_mem htk
  have hvol_le : volume A ≤ (I_hit.card : ℝ≥0∞) * ENNReal.ofReal h := by
    calc volume A
        ≤ volume (⋃ k ∈ I_hit, Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)) := measure_mono hcover
      _ ≤ ∑ k ∈ I_hit, volume (Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _k ∈ I_hit, ENNReal.ofReal h := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Real.volume_Ico]
          congr 1
          ring
      _ = (I_hit.card : ℝ≥0∞) * ENNReal.ofReal h := by simp
  have hreal_le : volume.real A ≤ (I_hit.card : ℝ) * h := by
    have hfin : (I_hit.card : ℝ≥0∞) * ENNReal.ofReal h ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    rw [Measure.real_def]
    calc (volume A).toReal
        ≤ ((I_hit.card : ℝ≥0∞) * ENNReal.ofReal h).toReal := ENNReal.toReal_mono hfin hvol_le
      _ = (I_hit.card : ℝ) * h := by simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le]
  have hcard : 2 * (q + 1) ≤ I_hit.card := by
    have h1 : δ ≤ (I_hit.card : ℝ) * (δ / (2 * (q + 1 : ℝ))) := hvol.trans hreal_le
    have h2 : (2 * (q + 1 : ℝ)) ≤ (I_hit.card : ℝ) := by
      have hpos : (0 : ℝ) < 2 * (q + 1 : ℝ) := by positivity
      have h3 : δ * (2 * (q + 1 : ℝ)) ≤ (I_hit.card : ℝ) * δ := by
        have := mul_le_mul_of_nonneg_right h1 hpos.le
        have h4 : (I_hit.card : ℝ) * (δ / (2 * (q + 1 : ℝ))) * (2 * (q + 1 : ℝ)) =
            (I_hit.card : ℝ) * δ := by field_simp [hpos.ne']
        linarith
      nlinarith
    exact_mod_cast h2
  let emb : Fin I_hit.card ↪o ℕ := I_hit.orderEmbOfFin rfl
  let idx : Fin (q + 1) → ℕ := fun i ↦ emb ⟨2 * i.val, by omega⟩
  have hidx_ne : ∀ i : Fin (q + 1),
      (A ∩ Ico ((idx i : ℝ) * h) (((idx i : ℝ) + 1) * h)).Nonempty := by
    intro i
    have hmem : idx i ∈ I_hit := Finset.orderEmbOfFin_mem I_hit rfl _
    exact (Finset.mem_filter.mp hmem).2
  let ρ : Fin (q + 1) → ℝ := fun i ↦ (hidx_ne i).choose
  have hρA : ∀ i, ρ i ∈ A := fun i ↦ ((hidx_ne i).choose_spec).1
  have hρI : ∀ i, ρ i ∈ Ico ((idx i : ℝ) * h) (((idx i : ℝ) + 1) * h) :=
    fun i ↦ ((hidx_ne i).choose_spec).2
  have hρ_sep : ∀ i j : Fin (q + 1), i ≠ j → h ≤ |ρ i - ρ j| := by
    have hlt_case : ∀ i j : Fin (q + 1), i < j → h ≤ ρ j - ρ i := by
      intro i j hij
      have h1 : emb ⟨2 * i.val, by omega⟩ < emb ⟨2 * i.val + 1, by omega⟩ :=
        emb.strictMono (by simp [Fin.lt_def])
      have h2 : emb ⟨2 * i.val + 1, by omega⟩ < emb ⟨2 * j.val, by omega⟩ :=
        emb.strictMono (by simp [Fin.lt_def]; omega)
      have hstep : idx i + 2 ≤ idx j := by change idx i < _ at h1; change _ < idx j at h2; omega
      have hstepR : ((idx i : ℝ) + 2) ≤ (idx j : ℝ) := by exact_mod_cast hstep
      have hi2 := (hρI i).2
      have hj1 := (hρI j).1
      nlinarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [abs_sub_comm]
      exact (hlt_case i j hlt).trans (le_abs_self _)
    · exact (hlt_case j i hgt).trans (le_abs_self _)
  have hρ_inj : Function.Injective ρ := by
    intro i j hij
    by_contra hne
    have hsep := hρ_sep i j hne
    rw [hij, sub_self, abs_zero] at hsep
    linarith
  have hpeq := eq_lagrange_sum ρ hρ_inj p hp
  have hpeval : p.eval 0 = ∑ i : Fin (q + 1), p.eval (ρ i) * (lagrangeBasis ρ i).eval 0 := by
    conv_lhs => rw [hpeq]
    change (Polynomial.evalRingHom 0) _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have hbasis_le : ∀ i : Fin (q + 1), |(lagrangeBasis ρ i).eval 0| ≤ (2 / h) ^ q := by
    intro i
    unfold lagrangeBasis
    change |(Polynomial.evalRingHom 0) _| ≤ _
    rw [map_prod, Finset.abs_prod]
    have hcard_er : (Finset.univ.erase i).card = q := by simp
    refine (finset_prod_abs_le (Finset.univ.erase i) _ (2 / h) (by positivity) ?_).trans_eq ?_
    · intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hsep : h ≤ |ρ i - ρ j| := hρ_sep i j hji.symm
      have hρj : |ρ j| ≤ 2 := by
        have hm := hAsub (hρA j)
        rw [abs_of_nonneg hm.1]
        exact hm.2
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X, zero_sub, abs_mul, abs_inv, abs_neg]
      rw [inv_mul_eq_div]
      exact div_le_div₀ (by positivity) hρj hh hsep
    · rw [hcard_er]
  have hpow : (2 / h) ^ q = (4 * (q + 1 : ℝ)) ^ q * δ ^ (-(q : ℝ)) := by
    have h2h : 2 / h = (4 * (q + 1 : ℝ)) * δ⁻¹ := by
      simp only [h]
      field_simp [hδ.ne']
      ring
    rw [h2h, mul_pow, Real.rpow_neg hδ.le, Real.rpow_natCast, inv_pow]
  rw [hpeval]
  calc |∑ i : Fin (q + 1), p.eval (ρ i) * (lagrangeBasis ρ i).eval 0|
      ≤ ∑ i : Fin (q + 1), |p.eval (ρ i) * (lagrangeBasis ρ i).eval 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (q + 1), |p.eval (ρ i)| * |(lagrangeBasis ρ i).eval 0| := by simp [abs_mul]
    _ ≤ ∑ _i : Fin (q + 1), b * (2 / h) ^ q := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul (hb (ρ i) (hρA i)) (hbasis_le i) (abs_nonneg _) hb0
    _ = (q + 1 : ℝ) * (4 * (q + 1 : ℝ)) ^ q * δ ^ (-(q : ℝ)) * b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpow]
        push_cast
        ring

private lemma volume_real_preimage_affine {m : ℕ} (x : E m) {l : ℝ} (hl : 0 < l)
    (A : Set (E m)) :
    volume.real ((fun z : E m ↦ x + l • z) ⁻¹' A) = (l⁻¹) ^ m * volume.real A := by
  have hpre : (fun z : E m ↦ x + l • z) ⁻¹' A =
      l⁻¹ • ((fun z : E m ↦ x + z) ⁻¹' A) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_smul_set]
    constructor
    · intro hz
      refine ⟨l • z, hz, ?_⟩
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    · rintro ⟨w, hw, rfl⟩
      rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
      exact hw
  rw [hpre, Measure.real_def, Measure.addHaar_smul, measure_preimage_add,
    ENNReal.toReal_mul, Measure.real_def]
  congr 1
  have hl' : 0 < l⁻¹ := inv_pos.mpr hl
  simp [abs_pow, abs_of_pos hl, abs_of_pos hl', ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hl'.le, ENNReal.toReal_ofReal (pow_nonneg hl'.le m),
    pow_nonneg hl.le m]

private lemma exists_ray_large_slice (m : ℕ) (hm : 1 ≤ m) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (S : Set (E m)), MeasurableSet S → S ⊆ Metric.closedBall (0 : E m) 1 →
        ∀ (v : ℝ), 0 < v → v * volume.real (Metric.closedBall (0 : E m) 1) ≤ volume.real S →
          ∀ y₀ ∈ Metric.closedBall (0 : E m) 1,
            ∃ u : E m, ‖u‖ = 1 ∧
              c * v ≤ volume.real {ρ : ℝ | ρ ∈ Icc (0 : ℝ) 2 ∧ y₀ + ρ • u ∈ S} := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨1 / ((m : ℝ) * (2 : ℝ) ^ m), by positivity, ?_⟩
  intro S hSm hSsub v hv hvol y₀ hy₀
  have hdim : Module.finrank ℝ (E m) = m := by simp
  haveI : Nontrivial (E m) := by
    by_contra h
    have hsub : Subsingleton (E m) := not_nontrivial_iff_subsingleton.mp h
    have h0 : Module.finrank ℝ (E m) = 0 := Module.finrank_zero_iff.mpr hsub
    omega
  have hball_ne0 : volume (Metric.closedBall (0 : E m) 1) ≠ 0 := by
    intro h0
    have hle : volume (Metric.ball (0 : E m) 1) ≤ volume (Metric.closedBall (0 : E m) 1) :=
      measure_mono Metric.ball_subset_closedBall
    rw [h0, nonpos_iff_eq_zero] at hle
    exact Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one) hle
  have hball_pos : 0 < volume.real (Metric.closedBall (0 : E m) 1) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hball_ne0 measure_closedBall_lt_top.ne
  set S' : Set (E m) := (fun z : E m ↦ y₀ + z) ⁻¹' S
  have hS'vol : volume S' = volume S := measure_preimage_add volume y₀ S
  set P : Set (Metric.sphere (0 : E m) 1 × Ioi (0 : ℝ)) :=
    {p | y₀ + (p.2 : ℝ) • (p.1 : E m) ∈ S}
  have hPm : MeasurableSet P := by
    have hcont : Continuous (fun p : Metric.sphere (0 : E m) 1 × Ioi (0 : ℝ) ↦
        y₀ + (p.2 : ℝ) • (p.1 : E m)) :=
      continuous_const.add
        ((continuous_subtype_val.comp continuous_snd).smul
          (continuous_subtype_val.comp continuous_fst))
    exact hSm.preimage hcont.measurable
  have hP_meas :
      ((volume : Measure (E m)).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (E m) - 1))) P =
        volume S := by
    have hmp := (volume : Measure (E m)).measurePreserving_homeomorphUnitSphereProd
    rw [← hmp.map_eq, Measure.map_apply (homeomorphUnitSphereProd (E m)).measurable hPm]
    have hcomap : ((volume : Measure (E m)).comap (Subtype.val : ({(0 : E m)}ᶜ : Set (E m)) → E m))
        (homeomorphUnitSphereProd (E m) ⁻¹' P) =
        volume ((Subtype.val : ({(0 : E m)}ᶜ : Set (E m)) → E m) ''
          (homeomorphUnitSphereProd (E m) ⁻¹' P)) := by
      calc ((volume : Measure (E m)).comap (Subtype.val : ({(0 : E m)}ᶜ : Set (E m)) → E m))
            (homeomorphUnitSphereProd (E m) ⁻¹' P)
          = ∫⁻ _ in homeomorphUnitSphereProd (E m) ⁻¹' P, (1 : ℝ≥0∞)
              ∂((volume : Measure (E m)).comap (Subtype.val : ({(0 : E m)}ᶜ : Set (E m)) → E m)) := by
            rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
        _ = ∫⁻ _ in (Subtype.val : ({(0 : E m)}ᶜ : Set (E m)) → E m) ''
              (homeomorphUnitSphereProd (E m) ⁻¹' P), (1 : ℝ≥0∞) ∂volume :=
            setLIntegral_subtype (measurableSet_singleton (0 : E m)).compl _ (fun _ : E m ↦ 1)
        _ = volume ((Subtype.val : ({(0 : E m)}ᶜ : Set (E m)) → E m) ''
              (homeomorphUnitSphereProd (E m) ⁻¹' P)) := by
            rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
    refine hcomap.trans ?_
    have himg : (Subtype.val : ({(0 : E m)}ᶜ : Set (E m)) → E m) ''
        (homeomorphUnitSphereProd (E m) ⁻¹' P) = S' \ {0} := by
      have hre : ∀ (z : ({(0 : E m)}ᶜ : Set (E m))),
          ((homeomorphUnitSphereProd (E m) z).2 : ℝ) •
            ((homeomorphUnitSphereProd (E m) z).1 : E m) = z.1 := by
        intro z
        first
        | have h := congr_arg Subtype.val ((homeomorphUnitSphereProd (E m)).symm_apply_apply z)
          rcases hp : homeomorphUnitSphereProd (E m) z with ⟨u, r⟩
          rw [hp] at h
          exact h
        | have h := congr_arg Subtype.val ((homeomorphUnitSphereProd (E m)).symm_apply_apply z)
          rcases hp : homeomorphUnitSphereProd (E m) z with ⟨u, r⟩
          rw [hp] at h
          simpa using h
        | have h := congr_arg Subtype.val ((homeomorphUnitSphereProd (E m)).symm_apply_apply z)
          rcases hp : homeomorphUnitSphereProd (E m) z with ⟨u, r⟩
          rw [hp] at h
          simpa [homeomorphUnitSphereProd] using h
        | have hzn : ‖(z : E m)‖ ≠ 0 := norm_ne_zero_iff.mpr z.2
          simp [smul_smul, mul_inv_cancel₀ hzn]
          done
        | have hzn : ‖(z : E m)‖ ≠ 0 := norm_ne_zero_iff.mpr z.2
          simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ hzn]
          done
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_diff, Set.mem_singleton_iff, P, S',
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨w, hmem, rfl⟩
        rw [hre w] at hmem
        exact ⟨hmem, w.2⟩
      · rintro ⟨hmem, hne⟩
        refine ⟨⟨z, hne⟩, ?_, rfl⟩
        rwa [hre ⟨z, hne⟩]
    have hdiff : volume (S' \ {0}) = volume S' := by
      apply le_antisymm (measure_mono Set.diff_subset)
      calc volume S' ≤ volume ((S' \ {0}) ∪ {0}) := measure_mono (fun z hz ↦ by
            by_cases h0 : z = 0
            · exact Or.inr h0
            · exact Or.inl ⟨hz, h0⟩)
        _ ≤ volume (S' \ {0}) + volume ({0} : Set (E m)) := measure_union_le _ _
        _ = volume (S' \ {0}) := by rw [measure_singleton, add_zero]
    rw [himg, hdiff, hS'vol]
  rw [Measure.prod_apply hPm] at hP_meas
  set slice : E m → Set ℝ := fun w ↦ {ρ : ℝ | ρ ∈ Icc (0 : ℝ) 2 ∧ y₀ + ρ • w ∈ S}
  have hslice_m : ∀ w : E m, MeasurableSet (slice w) := fun w ↦
    measurableSet_Icc.inter
      (hSm.preimage (continuous_const.add (continuous_id.smul continuous_const)).measurable)
  have hslice_bound : ∀ u : Metric.sphere (0 : E m) 1,
      Measure.volumeIoiPow (Module.finrank ℝ (E m) - 1) (Prod.mk u ⁻¹' P) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) * volume (slice u.1) := by
    intro u
    have ht : MeasurableSet (Prod.mk u ⁻¹' P) := hPm.preimage (by fun_prop)
    have hsub : (Subtype.val : Ioi (0 : ℝ) → ℝ) '' (Prod.mk u ⁻¹' P) ⊆ slice u.1 := by
      rintro a ⟨⟨r, hr⟩, hrt, rfl⟩
      have hrpos : 0 < r := hr
      have hSmem : y₀ + r • u.1 ∈ S := hrt
      have h1 : ‖y₀ + r • u.1‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hSsub hSmem
      have h2 : ‖y₀‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy₀
      have hu1 : ‖u.1‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using u.2
      have hnorm : ‖r • u.1‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hrpos.le, hu1, mul_one]
      have hr2 : r ≤ 2 := by
        have htri : ‖r • u.1‖ ≤ ‖y₀ + r • u.1‖ + ‖y₀‖ := by
          simpa [add_sub_cancel_left] using norm_sub_le (y₀ + r • u.1) y₀
        linarith
      exact ⟨⟨hrpos.le, hr2⟩, hSmem⟩
    rw [hdim, Measure.volumeIoiPow, withDensity_apply _ ht,
      setLIntegral_subtype measurableSet_Ioi _ fun a : ℝ ↦ ENNReal.ofReal (a ^ (m - 1))]
    calc ∫⁻ a in (Subtype.val : Ioi (0 : ℝ) → ℝ) '' (Prod.mk u ⁻¹' P),
            ENNReal.ofReal (a ^ (m - 1))
        ≤ ∫⁻ a in slice u.1, ENNReal.ofReal (a ^ (m - 1)) :=
          lintegral_mono_set hsub
      _ ≤ ∫⁻ _a in slice u.1, ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) := by
          refine setLIntegral_mono' (hslice_m u.1) fun a ha ↦ ?_
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.1.1 ha.1.2 (m - 1))
      _ = ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) * volume (slice u.1) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
  by_contra hno
  push_neg at hno
  have hle_u : ∀ u : Metric.sphere (0 : E m) 1,
      volume (slice u.1) ≤ ENNReal.ofReal (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v) := by
    intro u
    have hu1 : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
    have hlt : volume.real (slice u.1) < 1 / ((m : ℝ) * (2 : ℝ) ^ m) * v := hno u.1 hu1
    have hfin : volume (slice u.1) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (fun _ h ↦ h.1 : slice u.1 ⊆ Icc (0 : ℝ) 2))
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    rw [Measure.real_def] at hlt
    calc volume (slice u.1)
        = ENNReal.ofReal (volume (slice u.1)).toReal := (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v) := ENNReal.ofReal_le_ofReal hlt.le
  have hS_le : volume S ≤
      ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) * ENNReal.ofReal (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v) *
        ((m : ℝ≥0∞) * volume (Metric.closedBall (0 : E m) 1)) := by
    have hbm : volume (Metric.ball (0 : E m) 1) ≤ volume (Metric.closedBall (0 : E m) 1) :=
      measure_mono Metric.ball_subset_closedBall
    calc volume S
        = ∫⁻ u, Measure.volumeIoiPow (Module.finrank ℝ (E m) - 1) (Prod.mk u ⁻¹' P)
            ∂(volume : Measure (E m)).toSphere := hP_meas.symm
      _ ≤ ∫⁻ _u, ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) *
            ENNReal.ofReal (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v)
            ∂(volume : Measure (E m)).toSphere := by
          refine lintegral_mono fun u ↦ (hslice_bound u).trans ?_
          have hu := hle_u u
          gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) *
            ENNReal.ofReal (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v) *
            (volume : Measure (E m)).toSphere univ := by
          rw [lintegral_const]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) *
            ENNReal.ofReal (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v) *
            ((m : ℝ≥0∞) * volume (Metric.ball (0 : E m) 1)) := by
          rw [Measure.toSphere_apply_univ, hdim]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) *
            ENNReal.ofReal (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v) *
            ((m : ℝ≥0∞) * volume (Metric.closedBall (0 : E m) 1)) := by
          gcongr
  have hRHS_ne_top :
      ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) * ENNReal.ofReal (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v) *
        ((m : ℝ≥0∞) * volume (Metric.closedBall (0 : E m) 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_closedBall_lt_top.ne)
  have hreal : volume.real S ≤
      (2 : ℝ) ^ (m - 1) * (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v) *
        ((m : ℝ) * volume.real (Metric.closedBall (0 : E m) 1)) := by
    have hc_pos : 0 < 1 / ((m : ℝ) * (2 : ℝ) ^ m) * v := by positivity
    rw [Measure.real_def, Measure.real_def]
    calc (volume S).toReal
        ≤ (ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) * ENNReal.ofReal (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v) *
            ((m : ℝ≥0∞) * volume (Metric.closedBall (0 : E m) 1))).toReal :=
          ENNReal.toReal_mono hRHS_ne_top hS_le
      _ = (2 : ℝ) ^ (m - 1) * (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v) *
            ((m : ℝ) * (volume (Metric.closedBall (0 : E m) 1)).toReal) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hc_pos.le]
          simp
  have h2pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
  have hsimp : (2 : ℝ) ^ (m - 1) * (1 / ((m : ℝ) * (2 : ℝ) ^ m) * v) *
      ((m : ℝ) * volume.real (Metric.closedBall (0 : E m) 1)) =
      (1 / 2 : ℝ) * (v * volume.real (Metric.closedBall (0 : E m) 1)) := by
    rw [h2pow]
    have h2ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    field_simp [hm_pos.ne', h2ne] <;> ring
  rw [hsimp] at hreal
  have hprod_pos : 0 < v * volume.real (Metric.closedBall (0 : E m) 1) := mul_pos hv hball_pos
  linarith

/-- A polynomial of degree at most `q` on a ball is bounded by a power of the relative volume of a
subset times its supremum on the subset. -/
theorem poly_remez (m q : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 < C ∧
    ∀ (P : MvPolynomial (Fin m) ℝ), P.totalDegree ≤ q → ∀ (x : E m) (l : ℝ), 0 < l →
      ∀ (S : Set (E m)), MeasurableSet S → S ⊆ Metric.closedBall x l → ∀ v : ℝ, 0 < v →
        v * volume.real (Metric.closedBall x l) ≤ volume.real S → ∀ b : ℝ,
          (∀ y ∈ S, |MvPolynomial.eval (fun i ↦ y i) P| ≤ b) →
            ∀ y ∈ Metric.closedBall x l, |MvPolynomial.eval (fun i ↦ y i) P| ≤ C * v ^ (-(q : ℝ)) * b := by
  rcases exists_ray_large_slice m hm with ⟨cm, hcm, hray⟩
  rcases poly_remez_1d q with ⟨C1, hC1, h1d⟩
  refine ⟨C1 * cm ^ (-(q : ℝ)), by positivity, ?_⟩
  intro P hP x l hl S hSm hSsub v hv hvol b hb y hy
  set T : Set (E m) := (fun z : E m ↦ x + l • z) ⁻¹' S
  have hTm : MeasurableSet T :=
    hSm.preimage (((continuous_id : Continuous fun z : E m ↦ z).const_smul l).const_add x).measurable
  have hball : (fun z : E m ↦ x + l • z) ⁻¹' Metric.closedBall x l =
      Metric.closedBall (0 : E m) 1 := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      sub_zero, norm_smul, Real.norm_of_nonneg hl.le]
    constructor <;> intro h <;> nlinarith
  have hTsub : T ⊆ Metric.closedBall (0 : E m) 1 := by
    rw [← hball]
    exact Set.preimage_mono hSsub
  have hTvol : v * volume.real (Metric.closedBall (0 : E m) 1) ≤ volume.real T := by
    rw [← hball, volume_real_preimage_affine x hl, volume_real_preimage_affine x hl]
    have hpos : 0 < (l⁻¹) ^ m := pow_pos (inv_pos.mpr hl) m
    nlinarith
  set y₀ : E m := l⁻¹ • (y - x)
  have hy₀ : y₀ ∈ Metric.closedBall (0 : E m) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le]
    have hy' : ‖y - x‖ ≤ l := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hmul := mul_le_mul_of_nonneg_left hy' (inv_pos.mpr hl).le
    rwa [inv_mul_cancel₀ hl.ne'] at hmul
  rcases hray T hTm hTsub v hv hTvol y₀ hy₀ with ⟨u, _hu, hslice⟩
  set A : Set ℝ := {ρ : ℝ | ρ ∈ Icc (0 : ℝ) 2 ∧ y₀ + ρ • u ∈ T}
  have hAm : MeasurableSet A :=
    measurableSet_Icc.inter
      (hTm.preimage (continuous_const.add (continuous_id.smul continuous_const)).measurable)
  have hAsub : A ⊆ Icc (0 : ℝ) 2 := fun _ h ↦ h.1
  let g : Fin m → Polynomial ℝ := fun i ↦ Polynomial.C (y i) + Polynomial.C (l * u i) * Polynomial.X
  let p : Polynomial ℝ := MvPolynomial.aeval g P
  have hp_deg : p.natDegree ≤ q := by
    have hg : ∀ i, (g i).natDegree ≤ 1 := by
      intro i
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact Polynomial.natDegree_X_le
    exact (mvPoly_aeval_poly_natDegree P g hg).trans (by simpa using hP)
  have hp_zero : p.eval 0 = MvPolynomial.eval (fun i ↦ y i) P := by
    rw [mvPoly_aeval_poly_eval]
    simp [g]
  have hp_bound : ∀ ρ ∈ A, |p.eval ρ| ≤ b := by
    intro ρ hρ
    have hS_mem : x + l • (y₀ + ρ • u) ∈ S := hρ.2
    have hpt : x + l • (y₀ + ρ • u) = y + (l * ρ) • u := by
      rw [smul_add, ← add_assoc, smul_smul, mul_inv_cancel₀ hl.ne', one_smul,
        add_sub_cancel, smul_smul]
    rw [hpt] at hS_mem
    have hev : p.eval ρ = MvPolynomial.eval (fun i ↦ (y + (l * ρ) • u) i) P := by
      rw [mvPoly_aeval_poly_eval]
      refine congr_arg (fun f ↦ MvPolynomial.eval f P) (funext fun i ↦ ?_)
      simp only [g, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hev]
    exact hb _ hS_mem
  have hres := h1d p hp_deg A hAm hAsub (cm * v) (mul_pos hcm hv) hslice b hp_bound
  rw [hp_zero, Real.mul_rpow hcm.le hv.le] at hres
  linarith

private lemma poly_deriv_zero_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Polynomial ℝ), Q.natDegree ≤ d → ∀ b : ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, |Q.eval t| ≤ b) → |Q.derivative.eval 0| ≤ C * b := by
  let v : Fin (d + 1) → ℝ := fun k ↦ (k : ℝ) / (d + 1 : ℝ)
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hd : (d + 1 : ℝ) ≠ 0 := by positivity
    have h : (i : ℝ) = (j : ℝ) := (div_left_inj' hd).mp hij
    exact Fin.ext (by exact_mod_cast h)
  have hv_mem : ∀ k : Fin (d + 1), v k ∈ Icc (0 : ℝ) 1 := by
    intro k
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      exact_mod_cast le_of_lt k.isLt
  refine ⟨1 + ∑ k : Fin (d + 1), |(lagrangeBasis v k).derivative.eval 0|, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ k : Fin (d + 1), |(lagrangeBasis v k).derivative.eval 0| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  · intro Q hQ b hb
    have hb0 : 0 ≤ b := le_trans (abs_nonneg _) (hb 0 ⟨le_rfl, zero_le_one⟩)
    have hQeq := eq_lagrange_sum v hv_inj Q hQ
    have hderiv : Q.derivative.eval 0 =
        ∑ k : Fin (d + 1), Q.eval (v k) * (lagrangeBasis v k).derivative.eval 0 := by
      conv_lhs => rw [hQeq]
      rw [map_sum Polynomial.derivative]
      change (Polynomial.evalRingHom 0) _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp [Polynomial.derivative_mul, Polynomial.derivative_C]
    rw [hderiv]
    calc |∑ k : Fin (d + 1), Q.eval (v k) * (lagrangeBasis v k).derivative.eval 0|
        ≤ ∑ k : Fin (d + 1), |Q.eval (v k) * (lagrangeBasis v k).derivative.eval 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (d + 1), |Q.eval (v k)| * |(lagrangeBasis v k).derivative.eval 0| := by
          simp [abs_mul]
      _ ≤ ∑ k : Fin (d + 1), b * |(lagrangeBasis v k).derivative.eval 0| :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hb (v k) (hv_mem k)) (abs_nonneg _)
      _ = (∑ k : Fin (d + 1), |(lagrangeBasis v k).derivative.eval 0|) * b := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ (1 + ∑ k : Fin (d + 1), |(lagrangeBasis v k).derivative.eval 0|) * b := by
          nlinarith

private lemma differentiable_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → ℝ} (h : Differentiable ℝ f) (hfg : ∀ x, f x = g x) :
    Differentiable ℝ g := by
  have : f = g := funext hfg
  subst this
  exact h

private lemma mvPoly_eval_differentiable {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    Differentiable ℝ (fun w : E m ↦ MvPolynomial.eval (fun i ↦ w i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact differentiable_eq (differentiable_const a) (fun w ↦ by simp)
  | add p q hp hq => exact differentiable_eq (hp.add hq) (fun w ↦ by simp [map_add])
  | mul_X p i hp =>
    have hi : Differentiable ℝ (fun w : E m ↦ w i) := by
      let f : E m →ₗ[ℝ] ℝ :=
        { toFun := fun w ↦ w i
          map_add' := fun u v ↦ by simp
          map_smul' := fun c u ↦ by simp }
      exact differentiable_eq f.toContinuousLinearMap.differentiable (fun w ↦ by simp [f]; rfl)
    exact differentiable_eq (hp.mul hi) (fun w ↦ by simp [map_mul])

/-- A bound for the change of a polynomial on a ball over a small distance. -/
theorem poly_lipschitz (m q : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (P : MvPolynomial (Fin m) ℝ), P.totalDegree ≤ q → ∀ (x : E m) (l : ℝ), 0 < l → ∀ b : ℝ,
      (∀ y ∈ Metric.closedBall x l, |MvPolynomial.eval (fun i ↦ y i) P| ≤ b) →
        ∀ y ∈ Metric.closedBall x l, ∀ z ∈ Metric.closedBall x l,
          |MvPolynomial.eval (fun i ↦ y i) P - MvPolynomial.eval (fun i ↦ z i) P| ≤
            C * b * (‖y - z‖ / l) := by
  rcases poly_deriv_zero_bound (2 * q) with ⟨C, hC, hderiv_bd⟩
  refine ⟨C, hC, ?_⟩
  intro P hP x l hl b hb y hy z hz
  have hb0 : 0 ≤ b :=
    le_trans (abs_nonneg _) (hb x (Metric.mem_closedBall_self hl.le))
  by_cases hyz : y = z
  · subst hyz
    simp
  set φ : E m → ℝ := fun w ↦ MvPolynomial.eval (fun i ↦ w i) P
  have hφ_diff : Differentiable ℝ φ := mvPoly_eval_differentiable P
  set line : ℝ → E m := fun s ↦ y + s • (z - y)
  have hline_diff : Differentiable ℝ line :=
    (differentiable_const y).add (differentiable_id.smul_const (z - y))
  have hcomp_diff : Differentiable ℝ (φ ∘ line) := hφ_diff.comp hline_diff
  rcases exists_deriv_eq_slope (φ ∘ line) zero_lt_one hcomp_diff.continuous.continuousOn
      hcomp_diff.differentiableOn with ⟨s₀, hs₀, hslope⟩
  have hslope' : deriv (φ ∘ line) s₀ = φ z - φ y := by
    simpa [line, Function.comp] using hslope
  set w : E m := line s₀
  have hw_ball : w ∈ Metric.closedBall x l := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hwx : w - x = (1 - s₀) • (y - x) + s₀ • (z - x) := by
      simp only [w, line]
      module
    have hy' : ‖y - x‖ ≤ l := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hz' : ‖z - x‖ ≤ l := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [hwx]
    calc ‖(1 - s₀) • (y - x) + s₀ • (z - x)‖
        ≤ ‖(1 - s₀) • (y - x)‖ + ‖s₀ • (z - x)‖ := norm_add_le _ _
      _ = (1 - s₀) * ‖y - x‖ + s₀ * ‖z - x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs₀.2]),
            Real.norm_of_nonneg (le_of_lt hs₀.1)]
      _ ≤ (1 - s₀) * l + s₀ * l := by nlinarith [hs₀.1, hs₀.2]
      _ = l := by ring
  set v : E m := l⁻¹ • (w - x)
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le]
    have hw' : ‖w - x‖ ≤ l := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_ball
    have := mul_le_mul_of_nonneg_left hw' (inv_pos.mpr hl).le
    rwa [inv_mul_cancel₀ hl.ne'] at this
  have hzy_ne : ‖z - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hyz))
  have hzy_pos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyz))
  set u₀ : E m := ‖z - y‖⁻¹ • (z - y)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hzy_pos).le, inv_mul_cancel₀ hzy_ne]
  set σ : ℝ := if inner ℝ v u₀ ≤ 0 then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  set u : E m := σ • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hσ_abs, one_mul, hu₀_norm]
  have hinner : inner ℝ v u ≤ 0 := by
    dsimp [u, σ]
    split_ifs with h
    · simpa [inner_smul_right] using h
    · simp only [inner_smul_right, neg_mul, one_mul]
      linarith
  set γ : ℝ → E m := fun t ↦ x + l • ((1 - t ^ 2) • v + t • u)
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x l := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
    have hsq : ‖(1 - t ^ 2) • v + t • u‖ ^ 2 ≤ 1 := by
      have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hterm : (1 - t ^ 2) * (t * inner ℝ v u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1t (mul_nonpos_of_nonneg_of_nonpos ht.1 hinner)
      have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
      rw [norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm, one_pow, mul_one,
        inner_smul_left, inner_smul_right, conj_trivial]
      nlinarith [sq_nonneg (1 - t ^ 2), sq_nonneg t]
    have hnorm : ‖(1 - t ^ 2) • v + t • u‖ ≤ 1 := by
      nlinarith [norm_nonneg ((1 - t ^ 2) • v + t • u)]
    nlinarith
  let g : Fin m → Polynomial ℝ := fun i ↦
    Polynomial.C (x i) + Polynomial.C (l * v i) * (1 - Polynomial.X ^ 2) +
      Polynomial.C (l * u i) * Polynomial.X
  let Q : Polynomial ℝ := MvPolynomial.aeval g P
  have hQ_deg : Q.natDegree ≤ 2 * q := by
    have hg : ∀ i, (g i).natDegree ≤ 2 := by
      intro i
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left 2 Polynomial.natDegree_X_le)
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_X_le.trans (by norm_num)
    exact (mvPoly_aeval_poly_natDegree P g hg).trans (Nat.mul_le_mul_left 2 hP)
  have hQ_eval : ∀ t : ℝ, Q.eval t = φ (γ t) := by
    intro t
    rw [mvPoly_aeval_poly_eval]
    dsimp only [φ]
    refine congr_arg (fun f ↦ MvPolynomial.eval f P) (funext fun i ↦ ?_)
    simp only [g, γ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hQ_bd : |Q.derivative.eval 0| ≤ C * b := by
    apply hderiv_bd Q hQ_deg b
    intro t ht
    rw [hQ_eval t]
    exact hb (γ t) (hγ_ball t ht)
  have hγ0 : γ 0 = w := by
    simp only [γ, v, zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_mul, one_smul, zero_smul,
      add_zero, smul_smul, mul_inv_cancel₀ hl.ne', add_sub_cancel]
  have hγ_deriv : HasDerivAt γ (l • u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t ^ 2) 0 0 := by
      let p1 : Polynomial ℝ := 1 - Polynomial.X ^ 2
      have hp1 : (fun t : ℝ ↦ p1.eval t) = fun t : ℝ ↦ (1 : ℝ) - t ^ 2 := by
        ext t; simp [p1]
      have hd1 : p1.derivative.eval 0 = 0 := by
        simp [p1]
      have h := p1.hasDerivAt 0
      rw [hp1, hd1] at h
      exact h
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) • v) 0 0 := by
      simpa using h1.smul_const v
    have h3 : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    simpa [γ] using ((h2.add h3).const_smul l).const_add x
  set L : E m →L[ℝ] ℝ := fderiv ℝ φ w
  have hφw : HasFDerivAt φ L w := (hφ_diff w).hasFDerivAt
  have hφγ : HasDerivAt (φ ∘ γ) (L (l • u)) 0 := by
    have hφγ0 : HasFDerivAt φ L (γ 0) := by rwa [hγ0]
    exact hφγ0.comp_hasDerivAt 0 hγ_deriv
  have hQ0 : HasDerivAt (φ ∘ γ) (Q.derivative.eval 0) 0 := by
    have heq : (fun t ↦ Q.eval t) = φ ∘ γ := funext hQ_eval
    rw [← heq]
    exact Q.hasDerivAt 0
  have hQderiv_eq : Q.derivative.eval 0 = l * σ * L u₀ := by
    have := hQ0.unique hφγ
    rw [this, map_smul, map_smul]
    simp [u, smul_eq_mul, mul_assoc]
  have hline_d : HasDerivAt (φ ∘ line) (L (z - y)) s₀ := by
    have hl_d : HasDerivAt line (z - y) s₀ := by
      simpa [line] using ((hasDerivAt_id s₀).smul_const (z - y)).const_add y
    exact hφw.comp_hasDerivAt s₀ hl_d
  have hdiff_eq : φ z - φ y = ‖z - y‖ * L u₀ := by
    rw [← hslope', hline_d.deriv]
    have hzy_eq : z - y = ‖z - y‖ • u₀ := by
      simp [u₀, smul_smul, mul_inv_cancel₀ hzy_ne]
    conv_lhs => rw [hzy_eq]
    rw [map_smul, smul_eq_mul]
  have habs_eq : |φ y - φ z| = |Q.derivative.eval 0| * (‖y - z‖ / l) := by
    rw [abs_sub_comm, hdiff_eq, hQderiv_eq, norm_sub_rev]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hl, hσ_abs, mul_one, abs_of_nonneg (norm_nonneg _)]
    field_simp [hl.ne']
  rw [show MvPolynomial.eval (fun i ↦ y i) P - MvPolynomial.eval (fun i ↦ z i) P = φ y - φ z from rfl,
    habs_eq]
  exact mul_le_mul_of_nonneg_right hQ_bd (div_nonneg (norm_nonneg _) hl.le)

private lemma hasDerivAt_finset_sum {ι : Type*} (u : Finset ι) (A : ι → ℝ → ℝ) (A' : ι → ℝ)
    (x : ℝ) (h : ∀ i ∈ u, HasDerivAt (A i) (A' i) x) :
    HasDerivAt (fun y ↦ ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    have heq : (fun y ↦ ∑ i ∈ insert a s, A i y) = fun y ↦ A a y + ∑ i ∈ s, A i y := by
      ext y; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ y, f y = g y) (hd : f' = g') :
    HasDerivAt g g' x := by
  have : f = g := funext hfg
  subst this
  subst hd
  exact h

private lemma taylor_rem_bound : ∀ (n : ℕ) (g : ℝ → ℝ) (M : ℝ),
    ContDiff ℝ n g →
    (∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv n g t| ≤ M) →
    ∀ t ∈ Icc (0 : ℝ) 1,
      |g t - ∑ i ∈ Finset.range n, (iteratedDeriv i g 0 / (i.factorial : ℝ)) * t ^ i| ≤
        M * t ^ n / (n.factorial : ℝ)
  | 0, g, M, _, hM, t, ht => by simpa using hM t ht
  | n + 1, g, M, hg, hM, t, ht => by
    have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_cast)
    have hg_deriv : ContDiff ℝ (n : ℕ) (deriv g) := by
      have hg' : ContDiff ℝ ((n : ℕ) + 1) g := by
        push_cast at hg ⊢
        exact hg
      exact (contDiff_succ_iff_deriv.mp hg').2.2
    have hM' : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDeriv n (deriv g) s| ≤ M := by
      intro s hs
      rw [← iteratedDeriv_succ']
      exact hM s hs
    have ih := taylor_rem_bound n (deriv g) M hg_deriv hM'
    let h : ℝ → ℝ := fun s ↦
      g s - ∑ i ∈ Finset.range (n + 1), (iteratedDeriv i g 0 / (i.factorial : ℝ)) * s ^ i
    have hh0 : h 0 = 0 := by
      simp only [h, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, mul_one, iteratedDeriv_zero]
      simp [zero_pow (Nat.succ_ne_zero _)]
    have hh_deriv : ∀ s : ℝ, HasDerivAt h
        (deriv g s - ∑ i ∈ Finset.range n,
          (iteratedDeriv (i + 1) g 0 / (i.factorial : ℝ)) * s ^ i) s := by
      intro s
      have hsum : HasDerivAt
          (fun s : ℝ ↦ ∑ i ∈ Finset.range (n + 1),
            (iteratedDeriv i g 0 / (i.factorial : ℝ)) * s ^ i)
          (∑ i ∈ Finset.range n, (iteratedDeriv (i + 1) g 0 / (i.factorial : ℝ)) * s ^ i) s := by
        have heq : (fun s : ℝ ↦ ∑ i ∈ Finset.range (n + 1),
              (iteratedDeriv i g 0 / (i.factorial : ℝ)) * s ^ i) =
            (fun s : ℝ ↦ (∑ i ∈ Finset.range n,
              (iteratedDeriv (i + 1) g 0 / ((i + 1).factorial : ℝ)) * s ^ (i + 1)) +
              iteratedDeriv 0 g 0 / ((0 : ℕ).factorial : ℝ) * s ^ 0) := by
          ext x; exact Finset.sum_range_succ' _ n
        rw [heq]
        have hterm : ∀ i ∈ Finset.range n,
            HasDerivAt (fun s : ℝ ↦
              (iteratedDeriv (i + 1) g 0 / ((i + 1).factorial : ℝ)) * s ^ (i + 1))
              ((iteratedDeriv (i + 1) g 0 / (i.factorial : ℝ)) * s ^ i) s := by
          intro i _
          have hd := (hasDerivAt_pow (i + 1) s).const_mul
            (iteratedDeriv (i + 1) g 0 / ((i + 1).factorial : ℝ))
          convert hd using 1
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
          field_simp [hi1] <;> ring
        have h0 : HasDerivAt
            (fun s : ℝ ↦ iteratedDeriv 0 g 0 / ((0 : ℕ).factorial : ℝ) * s ^ 0) 0 s := by
          simpa using hasDerivAt_const s (iteratedDeriv 0 g 0)
        exact hasDerivAt_eq ((hasDerivAt_finset_sum (Finset.range n) _ _ s hterm).add h0)
          (fun y ↦ by simp) (by simp)
      exact hasDerivAt_eq ((hg_diff s).hasDerivAt.sub hsum)
        (fun y ↦ by simp [h]) rfl
    have hpow_deriv : ∀ s : ℝ,
        HasDerivAt (fun s : ℝ ↦ M * s ^ (n + 1) / ((n + 1).factorial : ℝ))
          (M * s ^ n / (n.factorial : ℝ)) s := by
      intro s
      have hd := ((hasDerivAt_pow (n + 1) s).const_mul M).div_const ((n + 1).factorial : ℝ)
      convert hd using 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn1] <;> ring
    have hdh_bd : ∀ s ∈ Icc (0 : ℝ) 1, |deriv h s| ≤ M * s ^ n / (n.factorial : ℝ) := by
      intro s hs
      rw [(hh_deriv s).deriv]
      simpa [iteratedDeriv_succ'] using ih s hs
    let ψ_pos : ℝ → ℝ := fun s ↦ h s - M * s ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hψ_pos_d : ∀ s : ℝ, HasDerivAt ψ_pos (deriv h s - M * s ^ n / (n.factorial : ℝ)) s := by
      intro s
      exact hasDerivAt_eq ((hh_deriv s).sub (hpow_deriv s))
        (fun y ↦ by simp [ψ_pos]) (by rw [(hh_deriv s).deriv])
    have hψ_pos_diff : Differentiable ℝ ψ_pos := fun s ↦ (hψ_pos_d s).differentiableAt
    have hψ_pos_anti : AntitoneOn ψ_pos (Icc (0 : ℝ) 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      · exact hψ_pos_diff.continuous.continuousOn
      · exact hψ_pos_diff.differentiableOn
      · intro s hs
        rw [(hψ_pos_d s).deriv]
        have := (abs_le.mp (hdh_bd s (interior_subset hs))).2
        linarith
    have hupper : h t ≤ M * t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hle := hψ_pos_anti ⟨le_rfl, zero_le_one⟩ ht ht.1
      have h0 : ψ_pos 0 = 0 := by simp [ψ_pos, hh0, zero_pow (Nat.succ_ne_zero n)]
      rw [h0] at hle
      dsimp [ψ_pos] at hle
      linarith
    let ψ_neg : ℝ → ℝ := fun s ↦ h s + M * s ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hψ_neg_d : ∀ s : ℝ, HasDerivAt ψ_neg (deriv h s + M * s ^ n / (n.factorial : ℝ)) s := by
      intro s
      exact hasDerivAt_eq ((hh_deriv s).add (hpow_deriv s))
        (fun y ↦ by simp [ψ_neg]) (by rw [(hh_deriv s).deriv])
    have hψ_neg_diff : Differentiable ℝ ψ_neg := fun s ↦ (hψ_neg_d s).differentiableAt
    have hψ_neg_mono : MonotoneOn ψ_neg (Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact hψ_neg_diff.continuous.continuousOn
      · exact hψ_neg_diff.differentiableOn
      · intro s hs
        rw [(hψ_neg_d s).deriv]
        have := (abs_le.mp (hdh_bd s (interior_subset hs))).1
        linarith
    have hlower : -(M * t ^ (n + 1) / ((n + 1).factorial : ℝ)) ≤ h t := by
      have hle := hψ_neg_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
      have h0 : ψ_neg 0 = 0 := by simp [ψ_neg, hh0, zero_pow (Nat.succ_ne_zero n)]
      rw [h0] at hle
      dsimp [ψ_neg] at hle
      linarith
    exact abs_le.mpr ⟨hlower, hupper⟩

private lemma iteratedDeriv_comp_line {m : ℕ} {f : E m → ℝ} {q : ℕ}
    (hf : ContDiff ℝ q f) (x v : E m) :
    ∀ i ≤ q, ∀ t : ℝ,
      iteratedDeriv i (fun s : ℝ ↦ f (x + s • v)) t =
        iteratedFDeriv ℝ i f (x + t • v) (fun _ : Fin i ↦ v) := by
  intro i
  induction i with
  | zero =>
    intro _ t
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ i ih =>
    intro hi t
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv i (fun s : ℝ ↦ f (x + s • v)) =
        fun s ↦ iteratedFDeriv ℝ i f (x + s • v) (fun _ : Fin i ↦ v) :=
      funext fun s ↦ ih (Nat.le_of_succ_le hi) s
    rw [heq]
    have hdiff_all : Differentiable ℝ (iteratedFDeriv ℝ i f) :=
      hf.differentiable_iteratedFDeriv (by norm_cast)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ i f) (x + t • v) := hdiff_all (x + t • v)
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ i f (x + s • v))
        (fderiv ℝ (iteratedFDeriv ℝ i f) (x + t • v) v) t :=
      hdiff.hasFDerivAt.comp_hasDerivAt t hline
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin i ↦ E m) ℝ (fun _ : Fin i ↦ v)
    have hev : HasDerivAt (fun s : ℝ ↦ ev (iteratedFDeriv ℝ i f (x + s • v)))
        (ev (fderiv ℝ (iteratedFDeriv ℝ i f) (x + t • v) v)) t :=
      ev.hasFDerivAt.comp_hasDerivAt t hcomp
    have hderiv : deriv (fun s : ℝ ↦ iteratedFDeriv ℝ i f (x + s • v) (fun _ : Fin i ↦ v)) t =
        fderiv ℝ (iteratedFDeriv ℝ i f) (x + t • v) v (fun _ : Fin i ↦ v) := by
      simpa [ev] using hev.deriv
    rw [hderiv]
    first
    | (rw [iteratedFDeriv_succ_apply_left]; try rfl; done)
    | (rw [iteratedFDeriv_succ_apply_right]; try rfl; done)

private lemma mvPoly_totalDegree_sum_le {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℝ) (d : ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma mvPoly_totalDegree_prod_le {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) ℝ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma euclidean_eq_sum_single {m : ℕ} (v : E m) :
    v = ∑ j : Fin m, (v j) • EuclideanSpace.single j (1 : ℝ) := by
  ext r
  let eval_r : E m →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ w r
      map_add' := fun u w ↦ by simp
      map_smul' := fun c w ↦ by simp }
  have heval : ∀ w : E m, eval_r w = w r := fun _ ↦ rfl
  change eval_r v = eval_r (∑ j : Fin m, (v j) • EuclideanSpace.single j (1 : ℝ))
  rw [map_sum]
  simp [heval, Pi.single_apply]

private noncomputable def multilinearToMvPoly {m i : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E m) ℝ) (x : E m) :
    MvPolynomial (Fin m) ℝ :=
  ∑ α : Fin i → Fin m,
    MvPolynomial.C (M (fun k ↦ EuclideanSpace.single (α k) (1 : ℝ))) *
      ∏ k : Fin i, (MvPolynomial.X (α k) - MvPolynomial.C (x (α k)))

private lemma multilinearToMvPoly_totalDegree {m i : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E m) ℝ) (x : E m) :
    (multilinearToMvPoly M x).totalDegree ≤ i := by
  unfold multilinearToMvPoly
  apply mvPoly_totalDegree_sum_le
  intro α _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (mvPoly_totalDegree_prod_le _ _).trans ?_
  calc ∑ k : Fin i, (MvPolynomial.X (α k) - MvPolynomial.C (x (α k))).totalDegree
      ≤ ∑ _k : Fin i, 1 := by
        apply Finset.sum_le_sum
        intro k _
        rw [sub_eq_add_neg, ← map_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · simp [MvPolynomial.totalDegree_X]
        · rw [MvPolynomial.totalDegree_C]
          omega
    _ = i := by simp

private lemma multilinearToMvPoly_eval {m i : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E m) ℝ) (x y : E m) :
    MvPolynomial.eval (fun j ↦ y j) (multilinearToMvPoly M x) = M (fun _ : Fin i ↦ y - x) := by
  have hvec : y - x = ∑ j : Fin m, (y j - x j) • EuclideanSpace.single j (1 : ℝ) := by
    simpa [PiLp.sub_apply] using euclidean_eq_sum_single (y - x)
  conv_rhs => rw [hvec]
  change _ = M.toMultilinearMap (fun _ : Fin i ↦ ∑ j : Fin m, (y j - x j) • EuclideanSpace.single j (1 : ℝ))
  rw [M.toMultilinearMap.map_sum]
  unfold multilinearToMvPoly
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  have hsmul := M.map_smul_univ (fun k ↦ y (α k) - x (α k))
    (fun k ↦ EuclideanSpace.single (α k) (1 : ℝ))
  change _ = M (fun k ↦ (y (α k) - x (α k)) • EuclideanSpace.single (α k) (1 : ℝ))
  rw [hsmul, smul_eq_mul, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp

private lemma contDiff_eq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n} {f g : V → W}
    (h : ContDiff ℝ n f) (hfg : ∀ x, f x = g x) : ContDiff ℝ n g := by
  have : f = g := funext hfg
  subst this
  exact h

/-- Taylor approximation by a polynomial on a ball. -/
theorem taylor_poly (m q : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (f : E m → ℝ) (B : ℝ), ContDiff ℝ (q + 1) f →
      (∀ p, ‖iteratedFDeriv ℝ (q + 1) f p‖ ≤ B) → ∀ (x : E m) (l : ℝ), 0 < l →
        ∃ P : MvPolynomial (Fin m) ℝ, P.totalDegree ≤ q ∧
          ∀ y ∈ Metric.closedBall x l,
            |f y - MvPolynomial.eval (fun i ↦ y i) P| ≤ C * B * l ^ (q + 1) := by
  refine ⟨1 / ((q + 1).factorial : ℝ), by positivity, ?_⟩
  intro f B hf hB x l hl
  let P : MvPolynomial (Fin m) ℝ :=
    ∑ i ∈ Finset.range (q + 1),
      MvPolynomial.C ((i.factorial : ℝ)⁻¹) * multilinearToMvPoly (iteratedFDeriv ℝ i f x) x
  refine ⟨P, ?_, ?_⟩
  · apply mvPoly_totalDegree_sum_le
    intro i hi
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (multilinearToMvPoly_totalDegree _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  · intro y hy
    have hyl : ‖y - x‖ ≤ l := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
    have hline_cd : ContDiff ℝ (q + 1) (fun t : ℝ ↦ x + t • (y - x)) :=
      contDiff_eq
        ((contDiff_const : ContDiff ℝ (q + 1) (fun _ : ℝ ↦ x)).add
          (contDiff_id.smul (contDiff_const : ContDiff ℝ (q + 1) (fun _ : ℝ ↦ y - x))))
        (fun t ↦ by simp)
    have hg : ContDiff ℝ (q + 1) g := hf.comp hline_cd
    have hf' : ContDiff ℝ ((q + 1 : ℕ)) f := by
      push_cast
      exact hf
    have hg' : ContDiff ℝ ((q + 1 : ℕ)) g := by
      push_cast
      exact hg
    have hM : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv (q + 1) g t| ≤ B * l ^ (q + 1) := by
      intro t _
      rw [iteratedDeriv_comp_line hf' x (y - x) (q + 1) le_rfl t]
      rw [← Real.norm_eq_abs]
      calc ‖iteratedFDeriv ℝ (q + 1) f (x + t • (y - x)) (fun _ : Fin (q + 1) ↦ y - x)‖
          ≤ ‖iteratedFDeriv ℝ (q + 1) f (x + t • (y - x))‖ * ∏ _k : Fin (q + 1), ‖y - x‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ (q + 1) f (x + t • (y - x))‖ * ‖y - x‖ ^ (q + 1) := by simp
        _ ≤ B * l ^ (q + 1) := by
            have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB x)
            exact mul_le_mul (hB _) (pow_le_pow_left₀ (norm_nonneg _) hyl _) (by positivity) hB0
    have hrem := taylor_rem_bound (q + 1) g (B * l ^ (q + 1)) hg' hM 1
      ⟨zero_le_one, le_rfl⟩
    have hg1 : g 1 = f y := by simp [g]
    have hPeval : MvPolynomial.eval (fun j ↦ y j) P =
        ∑ i ∈ Finset.range (q + 1), (iteratedDeriv i g 0 / (i.factorial : ℝ)) * (1 : ℝ) ^ i := by
      dsimp [P]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul, MvPolynomial.eval_C, multilinearToMvPoly_eval]
      have hid := iteratedDeriv_comp_line hf' x (y - x) i
        (Nat.le_of_lt (Finset.mem_range.mp hi)) 0
      simp only [zero_smul, add_zero] at hid
      rw [hid, one_pow, mul_one, div_eq_inv_mul]
    rw [hg1, ← hPeval] at hrem
    exact hrem.trans_eq (by ring)

end KPlane
