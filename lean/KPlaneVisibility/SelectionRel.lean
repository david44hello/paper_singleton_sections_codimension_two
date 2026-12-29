-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.Chart

/-!
# The relation for the measurable choice

Matrices together with a separation modulus and a Frostman probability measure on the singleton section.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

/-- The points of `K` whose projection stays away from the projections of all other points of `K`,
with a quantitative modulus `q`. -/
def Fq (A : Mat k m) (K : Set (Z k m)) (q : ℕ → ℕ) : Set (Z k m) :=
  {z | z ∈ K ∧ ∀ j : ℕ, ∀ w ∈ K, 1 / ((j : ℝ) + 1) < dist z w →
    1 / ((q (j + 1) : ℝ) + 1) ≤ ‖PA A w - PA A z‖}

/-- Pairs of a matrix in the box and a choice `(q, ν)`: `ν` is a probability measure on `K` with ball
exponent `s` and constant `q 0`, carried by `Fq A K q`. -/
def Rel (K : Set (Z k m)) (s b : ℝ) : Set (Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K)) :=
  {p | p.1 ∈ box k m b ∧
    (∀ x : Z k m, ∀ r : ℝ, 0 < r → ((p.2.2 : Measure K).map Subtype.val) (Metric.closedBall x r) ≤
      ENNReal.ofReal ((p.2.1 0 : ℝ) * r ^ s)) ∧
    ((p.2.2 : Measure K).map Subtype.val) (Fq p.1 K p.2.1)ᶜ = 0}

/-! ### Helper lemmas -/

/-- `P_A z` depends continuously on the pair `(A, z)`. -/
private theorem sr_continuous_PA₂ : Continuous fun p : Mat k m × Z k m ↦ PA p.1 p.2 := by
  have h1 : Continuous fun p : Mat k m × Z k m ↦ Matrix.mulVec p.1 (WithLp.ofLp p.2.1) :=
    Continuous.matrix_mulVec continuous_fst
      ((PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)).comp (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun p : Mat k m × Z k m ↦
      (WithLp.toLp 2 (Matrix.mulVec p.1 (WithLp.ofLp p.2.1)) : E m) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp h1
  have h3 : (fun p : Mat k m × Z k m ↦ PA p.1 p.2) = fun p : Mat k m × Z k m ↦
      p.2.2 - (WithLp.toLp 2 (Matrix.mulVec p.1 (WithLp.ofLp p.2.1)) : E m) := by
    funext p
    first
      | rfl
      | (simp only [PA, Matrix.toLpLin_apply]; done)
      | (simp [PA, Matrix.toLpLin_apply]; done)
  rw [h3]
  exact (continuous_snd.comp continuous_snd).sub h2

private theorem sr_continuous_PA (A : Mat k m) : Continuous fun z : Z k m ↦ PA A z :=
  sr_continuous_PA₂.comp (continuous_const.prodMk continuous_id)

private theorem sr_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity

/-- The points that violate the modulus form an open set, jointly in the matrix, the modulus and
the point. -/
private theorem sr_isOpen_bad (K : Set (Z k m)) :
    IsOpen {p : (Mat k m × (ℕ → ℕ)) × Z k m | ∃ j : ℕ, ∃ w ∈ K,
      1 / ((j : ℝ) + 1) < dist p.2 w ∧
        ‖PA p.1.1 w - PA p.1.1 p.2‖ < 1 / ((p.1.2 (j + 1) : ℝ) + 1)} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨j, w, hw, h1, h2⟩
  have c0 : Continuous fun p : (Mat k m × (ℕ → ℕ)) × Z k m ↦ dist p.2 w :=
    continuous_snd.dist continuous_const
  have c1 : Continuous fun p : (Mat k m × (ℕ → ℕ)) × Z k m ↦
      ‖PA p.1.1 w - PA p.1.1 p.2‖ := by
    have e1 : Continuous fun p : (Mat k m × (ℕ → ℕ)) × Z k m ↦ PA p.1.1 w :=
      sr_continuous_PA₂.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)
    have e2 : Continuous fun p : (Mat k m × (ℕ → ℕ)) × Z k m ↦ PA p.1.1 p.2 :=
      sr_continuous_PA₂.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact (e1.sub e2).norm
  have c2 : Continuous fun p : (Mat k m × (ℕ → ℕ)) × Z k m ↦
      1 / ((p.1.2 (j + 1) : ℝ) + 1) := by
    have e1 : Continuous fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := continuous_of_discreteTopology
    have e2 : Continuous fun p : (Mat k m × (ℕ → ℕ)) × Z k m ↦ p.1.2 (j + 1) :=
      (continuous_apply (j + 1)).comp (continuous_snd.comp continuous_fst)
    exact e1.comp e2
  have o1 := (isOpen_lt continuous_const c0).mem_nhds h1
  have o2 := (isOpen_lt c1 c2).mem_nhds h2
  filter_upwards [o1, o2] with p' h1' h2'
  exact ⟨j, w, hw, h1', h2'⟩

private theorem sr_notMem_Fq {A : Mat k m} {K : Set (Z k m)} {q : ℕ → ℕ} {z : Z k m}
    (hz : z ∈ K) : z ∉ Fq A K q ↔ ∃ j : ℕ, ∃ w ∈ K,
      1 / ((j : ℝ) + 1) < dist z w ∧ ‖PA A w - PA A z‖ < 1 / ((q (j + 1) : ℝ) + 1) := by
  constructor
  · intro h
    by_contra hne
    refine h ⟨hz, fun j w hw hd ↦ ?_⟩
    by_contra hlt
    exact hne ⟨j, w, hw, hd, not_le.1 hlt⟩
  · rintro ⟨j, w, hw, hd, hlt⟩ h
    exact absurd (h.2 j w hw hd) (not_le.2 hlt)

/-- One step of the modulus. -/
private theorem sr_step {K F : Set (Z k m)} (hK : IsCompact K) (hF : IsCompact F) (A : Mat k m)
    (hFs : F ⊆ sing A K) (j : ℕ) : ∃ N : ℕ, ∀ z ∈ F, ∀ w ∈ K, 1 / ((j : ℝ) + 1) < dist z w →
      1 / ((N : ℝ) + 1) ≤ ‖PA A w - PA A z‖ := by
  have hC : IsCompact ((F ×ˢ K) ∩ {p : Z k m × Z k m | 1 / ((j : ℝ) + 1) ≤ dist p.1 p.2}) :=
    (hF.prod hK).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hf : Continuous fun p : Z k m × Z k m ↦ ‖PA A p.2 - PA A p.1‖ :=
    (((sr_continuous_PA A).comp continuous_snd).sub
      ((sr_continuous_PA A).comp continuous_fst)).norm
  rcases Set.eq_empty_or_nonempty
    ((F ×ˢ K) ∩ {p : Z k m × Z k m | 1 / ((j : ℝ) + 1) ≤ dist p.1 p.2}) with he | hne
  · refine ⟨0, fun z hz w hw hd ↦ ?_⟩
    have hmem : (z, w) ∈ (F ×ˢ K) ∩ {p : Z k m × Z k m | 1 / ((j : ℝ) + 1) ≤ dist p.1 p.2} :=
      ⟨⟨hz, hw⟩, hd.le⟩
    rw [he] at hmem
    exact hmem.elim
  · obtain ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, hmin⟩ := hC.exists_isMinOn hne hf.continuousOn
    have hpos : 0 < ‖PA A p.2 - PA A p.1‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro h
      have h1 : p.2 = p.1 := (hFs hp1).2 p.2 hp2 h
      have h2 : 1 / ((j : ℝ) + 1) ≤ dist p.1 p.2 := hp3
      rw [h1, dist_self] at h2
      exact absurd h2 (not_le.2 (sr_pos j))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
    refine ⟨N, fun z hz w hw hd ↦ hN.le.trans ?_⟩
    have hmem : (z, w) ∈ (F ×ˢ K) ∩ {p : Z k m × Z k m | 1 / ((j : ℝ) + 1) ≤ dist p.1 p.2} :=
      ⟨⟨hz, hw⟩, hd.le⟩
    have h5 := isMinOn_iff.1 hmin (z, w) hmem
    exact h5

/-- The mass of an open set is lower semicontinuous. -/
private theorem sr_isOpen_lt_measure {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] {G : Set Ω} (hG : IsOpen G) (c : ℝ≥0∞) :
    IsOpen {ν : ProbabilityMeasure Ω | c < (ν : Measure Ω) G} := by
  rw [isOpen_iff_mem_nhds]
  intro ν hν
  have h1 : (ν : Measure Ω) G ≤
      Filter.liminf (fun ν' : ProbabilityMeasure Ω ↦ (ν' : Measure Ω) G) (𝓝 ν) :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (μs := fun ν' : ProbabilityMeasure Ω ↦ ν') Filter.tendsto_id hG
  have h2 : c < (ν : Measure Ω) G := hν
  exact Filter.eventually_lt_of_lt_liminf (h2.trans_le h1)

/-- Closed balls may be replaced by open balls in the ball condition. -/
private theorem sr_ball_iff {K : Set (Z k m)} (ν : Measure K) (N s : ℝ) :
    (∀ x : Z k m, ∀ r : ℝ, 0 < r → (ν.map Subtype.val) (Metric.closedBall x r) ≤
      ENNReal.ofReal (N * r ^ s)) ↔
    ∀ x : Z k m, ∀ r : ℝ, 0 < r →
      ν ((Subtype.val : K → Z k m) ⁻¹' Metric.ball x r) ≤ ENNReal.ofReal (N * r ^ s) := by
  constructor
  · intro h x r hr
    have h1 := h x r hr
    rw [Measure.map_apply measurable_subtype_coe Metric.isClosed_closedBall.measurableSet] at h1
    exact (measure_mono (Set.preimage_mono Metric.ball_subset_closedBall)).trans h1
  · intro h x r hr
    rw [Measure.map_apply measurable_subtype_coe Metric.isClosed_closedBall.measurableSet]
    have hc : Tendsto (fun t : ℝ ↦ N * t ^ s) (𝓝 r) (𝓝 (N * r ^ s)) :=
      (Real.continuousAt_rpow_const r s (Or.inl hr.ne')).tendsto.const_mul N
    have ht : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (N * t ^ s)) (𝓝[>] r)
        (𝓝 (ENNReal.ofReal (N * r ^ s))) :=
      ENNReal.tendsto_ofReal (hc.mono_left nhdsWithin_le_nhds)
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t htr
    have htr' : r < t := htr
    exact (measure_mono (Set.preimage_mono (Metric.closedBall_subset_ball htr'))).trans
      (h x t (hr.trans htr'))

private theorem sr_isClosed_box (K : Set (Z k m)) (b : ℝ) :
    IsClosed {p : Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K) | p.1 ∈ box k m b} := by
  have h : {p : Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K) | p.1 ∈ box k m b} =
      ⋂ i : Fin m, ⋂ j : Fin k,
        {p : Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K) | |p.1 i j| ≤ b} := by
    ext p
    constructor
    · intro hp
      exact Set.mem_iInter.2 fun i ↦ Set.mem_iInter.2 fun j ↦ hp i j
    · intro hp i j
      exact Set.mem_iInter.1 (Set.mem_iInter.1 hp i) j
  rw [h]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  have hc : Continuous fun p : Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K) ↦ p.1 i j :=
    continuous_fst.matrix_elem i j
  exact isClosed_le (continuous_abs.comp hc) continuous_const

private theorem sr_isClosed_ball (K : Set (Z k m)) (s : ℝ) :
    IsClosed {p : Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K) |
      ∀ x : Z k m, ∀ r : ℝ, 0 < r →
        ((p.2.2 : Measure K).map Subtype.val) (Metric.closedBall x r) ≤
          ENNReal.ofReal ((p.2.1 0 : ℝ) * r ^ s)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have hp1 : ¬ ∀ x : Z k m, ∀ r : ℝ, 0 < r →
      (p.2.2 : Measure K) ((Subtype.val : K → Z k m) ⁻¹' Metric.ball x r) ≤
        ENNReal.ofReal ((p.2.1 0 : ℝ) * r ^ s) :=
    fun h ↦ hp ((sr_ball_iff (p.2.2 : Measure K) (p.2.1 0 : ℝ) s).2 h)
  push Not at hp1
  obtain ⟨x, r, hr, hlt⟩ := hp1
  have hG : IsOpen ((Subtype.val : K → Z k m) ⁻¹' Metric.ball x r) :=
    Metric.isOpen_ball.preimage continuous_subtype_val
  have c1 : Continuous fun p : Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K) ↦ p.2.1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  have c2 : Continuous fun p : Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K) ↦ p.2.2 :=
    continuous_snd.comp continuous_snd
  have o1 : ∀ᶠ p' in 𝓝 p, p'.2.1 0 = p.2.1 0 :=
    ((isOpen_discrete ({p.2.1 0} : Set ℕ)).preimage c1).mem_nhds rfl
  have o2 := ((sr_isOpen_lt_measure hG
    (ENNReal.ofReal ((p.2.1 0 : ℝ) * r ^ s))).preimage c2).mem_nhds hlt
  filter_upwards [o1, o2] with p' h1 h2 hmem
  have h3 := (sr_ball_iff (p'.2.2 : Measure K) (p'.2.1 0 : ℝ) s).1 hmem x r hr
  rw [h1] at h3
  exact absurd h3 (not_le.2 h2)

/-- `Fq` is a compact subset of the singleton section. -/
theorem isCompact_Fq {K : Set (Z k m)} (hK : IsCompact K) (A : Mat k m) (q : ℕ → ℕ) :
    IsCompact (Fq A K q) ∧ Fq A K q ⊆ sing A K := by
  constructor
  · have ho := (sr_isOpen_bad K).preimage
      (continuous_const.prodMk continuous_id : Continuous fun z : Z k m ↦ ((A, q), z))
    convert hK.diff ho using 1
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, fun h ↦ (sr_notMem_Fq hz.1).2 h hz⟩
    · rintro ⟨hz, h⟩
      by_contra hn
      exact h ((sr_notMem_Fq hz).1 hn)
  · intro z hz
    refine ⟨hz.1, fun w hw h ↦ ?_⟩
    by_contra hne
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (dist_pos.2 (Ne.symm hne))
    have h1 := hz.2 j w hw hj
    rw [h, sub_self, norm_zero] at h1
    exact absurd h1 (not_le.2 (sr_pos _))

/-- Every compact subset of the singleton section has a modulus. -/
theorem exists_modulus {K F : Set (Z k m)} (hK : IsCompact K) (hF : IsCompact F) (A : Mat k m)
    (hFs : F ⊆ sing A K) (N : ℕ) : ∃ q : ℕ → ℕ, q 0 = N ∧ F ⊆ Fq A K q := by
  choose f hf using sr_step hK hF A hFs
  refine ⟨fun n ↦ Nat.casesOn n N f, rfl, fun z hz ↦ ⟨(hFs hz).1, fun j w hw hd ↦ ?_⟩⟩
  exact hf j z hz w hw hd

/-- The singleton section of a compact set is a Borel set. -/
theorem measurableSet_sing {K : Set (Z k m)} (hK : IsCompact K) (A : Mat k m) :
    MeasurableSet (sing A K) := by
  have hG : ∀ j : ℕ, IsCompact (Prod.fst '' ((K ×ˢ K) ∩ {p : Z k m × Z k m |
      1 / ((j : ℝ) + 1) ≤ dist p.1 p.2 ∧ PA A p.2 = PA A p.1})) := fun j ↦
    ((hK.prod hK).inter_right
      ((isClosed_le continuous_const (continuous_fst.dist continuous_snd)).inter
        (isClosed_eq ((sr_continuous_PA A).comp continuous_snd)
          ((sr_continuous_PA A).comp continuous_fst)))).image continuous_fst
  have h : sing A K = K \ ⋃ j : ℕ, Prod.fst '' ((K ×ˢ K) ∩ {p : Z k m × Z k m |
      1 / ((j : ℝ) + 1) ≤ dist p.1 p.2 ∧ PA A p.2 = PA A p.1}) := by
    ext z
    constructor
    · intro hz
      refine ⟨hz.1, fun hU ↦ ?_⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
      obtain ⟨p, ⟨⟨_, hp2⟩, hp3, hp4⟩, rfl⟩ := hj
      have h1 : p.2 = p.1 := hz.2 p.2 hp2 hp4
      rw [h1, dist_self] at hp3
      exact absurd hp3 (not_le.2 (sr_pos j))
    · rintro ⟨hz, hU⟩
      refine ⟨hz, fun w hw h ↦ ?_⟩
      by_contra hne
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (dist_pos.2 (Ne.symm hne))
      exact hU (Set.mem_iUnion.2 ⟨j, (z, w), ⟨⟨hz, hw⟩, hj.le, h⟩, rfl⟩)
  rw [h]
  exact hK.isClosed.measurableSet.diff
    (MeasurableSet.iUnion fun j ↦ (hG j).isClosed.measurableSet)

private theorem sr_isClosed_carried {K : Set (Z k m)} (hK : IsCompact K) :
    IsClosed {p : Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K) |
      ((p.2.2 : Measure K).map Subtype.val) (Fq p.1 K p.2.1)ᶜ = 0} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcl : ∀ (A : Mat k m) (q : ℕ → ℕ), IsClosed (Fq A K q) := fun A q ↦
    (isCompact_Fq hK A q).1.isClosed
  have hmap : ∀ p : Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K),
      ((p.2.2 : Measure K).map Subtype.val) (Fq p.1 K p.2.1)ᶜ =
        (p.2.2 : Measure K) ((Subtype.val : K → Z k m) ⁻¹' (Fq p.1 K p.2.1)ᶜ) := fun p ↦
    Measure.map_apply measurable_subtype_coe (hcl _ _).measurableSet.compl
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have hp1 : ((p.2.2 : Measure K).map Subtype.val) (Fq p.1 K p.2.1)ᶜ ≠ 0 := hp
  rw [hmap p] at hp1
  have hU : IsOpen ((Subtype.val : K → Z k m) ⁻¹' (Fq p.1 K p.2.1)ᶜ) :=
    (hcl _ _).isOpen_compl.preimage continuous_subtype_val
  obtain ⟨C, hCU, hC, hCpos⟩ := hU.exists_lt_isCompact (pos_iff_ne_zero.2 hp1)
  have cS : Continuous fun x : (Mat k m × (ℕ → ℕ)) × K ↦ (x.1, (x.2 : Z k m)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hS := (sr_isOpen_bad K).preimage cS
  obtain ⟨u, v, hu, hv, hpu, hCv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := ((p.1, p.2.1) : Mat k m × (ℕ → ℕ)))) hC hS (by
      rintro ⟨a, z⟩ ⟨ha, hz⟩
      have ha' : a = (p.1, p.2.1) := ha
      subst ha'
      exact (sr_notMem_Fq z.2).1 (hCU hz))
  have c1 : Continuous fun p : Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K) ↦ (p.1, p.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have c2 : Continuous fun p : Mat k m × ((ℕ → ℕ) × ProbabilityMeasure K) ↦ p.2.2 :=
    continuous_snd.comp continuous_snd
  have hvpos : (0 : ℝ≥0∞) < (p.2.2 : Measure K) v := hCpos.trans_le (measure_mono hCv)
  have o1 := (hu.preimage c1).mem_nhds (hpu rfl)
  have o2 := ((sr_isOpen_lt_measure hv 0).preimage c2).mem_nhds hvpos
  filter_upwards [o1, o2] with p' h1 h2 hmem
  have h3 : ((p'.2.2 : Measure K).map Subtype.val) (Fq p'.1 K p'.2.1)ᶜ = 0 := hmem
  rw [hmap p'] at h3
  have hsub : v ⊆ (Subtype.val : K → Z k m) ⁻¹' (Fq p'.1 K p'.2.1)ᶜ := by
    intro z hz
    have hbad := huv (show ((p'.1, p'.2.1), z) ∈ u ×ˢ v from ⟨h1, hz⟩)
    exact (sr_notMem_Fq z.2).2 hbad
  have h4 : (0 : ℝ≥0∞) < (p'.2.2 : Measure K) v := h2
  exact absurd (measure_mono_null hsub h3) h4.ne'

/-- The relation is closed. -/
theorem isClosed_Rel {K : Set (Z k m)} (hK : IsCompact K) (s b : ℝ) : IsClosed (Rel K s b) :=
  (sr_isClosed_box K b).inter ((sr_isClosed_ball K s).inter (sr_isClosed_carried hK))

end KPlane
