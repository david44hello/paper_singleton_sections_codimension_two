-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.SelectionFrostman
public import KPlaneVisibility.External.Tree

/-!
# Measurable choice of the test measures

If the singleton sections are large for many matrices, there is a measurable family of Frostman measures on them.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KPlane

variable {k m : ℕ}

private lemma isClosed_box (k m : ℕ) (b : ℝ) : IsClosed (box k m b) := by
  have h : box k m b = ⋂ i : Fin m, ⋂ j : Fin k, {A : Mat k m | |A i j| ≤ b} := by
    ext A
    simp [box]
  rw [h]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have hc : Continuous (fun A : Mat k m => |A i j|) := by
    change Continuous (fun A : Fin m → Fin k → ℝ => |A i j|)
    exact ((continuous_apply j).comp (continuous_apply i)).abs
  exact isClosed_le hc continuous_const

private lemma polishSpace_Mat (k m : ℕ) : PolishSpace (Mat k m) :=
  inferInstanceAs (PolishSpace (Fin m → Fin k → ℝ))

private lemma polishSpace_probabilityMeasure {K : Set (Z k m)} (hK : IsCompact K) :
    PolishSpace (ProbabilityMeasure K) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : MetricSpace (ProbabilityMeasure K) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure K)
  haveI : CompleteSpace (ProbabilityMeasure K) :=
    completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  haveI : TopologicalSpace.SeparableSpace (ProbabilityMeasure K) := by
    have hcov : ∀ n : ℕ, ∃ t : Finset (ProbabilityMeasure K),
        (univ : Set (ProbabilityMeasure K)) ⊆
          ⋃ x ∈ t, Metric.ball x (1 / ((n : ℝ) + 1)) := fun n =>
      isCompact_univ.elim_finite_subcover
        (fun x : ProbabilityMeasure K => Metric.ball x (1 / ((n : ℝ) + 1)))
        (fun _ => Metric.isOpen_ball)
        (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
    choose t ht_cov using hcov
    refine ⟨⟨⋃ n : ℕ, (t n : Set (ProbabilityMeasure K)),
      Set.countable_iUnion fun n => (t n).finite_toSet.countable, ?_⟩⟩
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hx : x ∈ ⋃ y ∈ t n, Metric.ball y (1 / ((n : ℝ) + 1)) := ht_cov n (mem_univ x)
    obtain ⟨y, hy_tn, hxy⟩ := mem_iUnion₂.mp hx
    exact ⟨y, mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr hy_tn⟩, (Metric.mem_ball.mp hxy).trans hn⟩
  haveI : SecondCountableTopology (ProbabilityMeasure K) := inferInstance
  infer_instance

private lemma isClosed_analyticSet {α : Type*} [TopologicalSpace α] [PolishSpace α]
    {s : Set α} (hs : IsClosed s) : AnalyticSet s := by
  letI : MeasurableSpace α := borel α
  haveI : BorelSpace α := ⟨rfl⟩
  exact hs.measurableSet.analyticSet

private lemma measure_iUnion_eq_iSup_of_monotone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : ℕ → Set α} (hs : Monotone s) :
    μ (⋃ n, s n) = ⨆ n, μ (s n) := by
  classical
  apply le_antisymm _ (iSup_le fun n => measure_mono (subset_iUnion s n))
  let t : ℕ → Set α := fun n => ⋂ k, ⋂ (_ : n ≤ k), toMeasurable μ (s k)
  have ht_meas : ∀ n, MeasurableSet (t n) := fun n =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_toMeasurable μ (s k)
  have hs_sub_t : ∀ n, s n ⊆ t n := fun n x hx =>
    mem_iInter.mpr fun k => mem_iInter.mpr fun hnk => subset_toMeasurable μ (s k) (hs hnk hx)
  have ht_mono : Monotone t := fun i j hij x hx =>
    mem_iInter.mpr fun k => mem_iInter.mpr fun hjk =>
      mem_iInter.mp (mem_iInter.mp hx k) (hij.trans hjk)
  have ht_le : ∀ n, μ (t n) ≤ μ (s n) := fun n =>
    (measure_mono fun x hx => mem_iInter.mp (mem_iInter.mp hx n) le_rfl).trans_eq
      (measure_toMeasurable (s n))
  let d : ℕ → Set α := fun n => match n with
    | 0 => t 0
    | k + 1 => t (k + 1) \ t k
  have hd_meas : ∀ n, MeasurableSet (d n) := fun n => by
    cases n with
    | zero => exact ht_meas 0
    | succ k => exact (ht_meas (k + 1)).diff (ht_meas k)
  have hd_sub : ∀ n, d n ⊆ t n := fun n => by
    cases n with
    | zero => exact Subset.rfl
    | succ k => exact diff_subset
  have hd_disj : Pairwise (Function.onFun Disjoint d) := by
    intro i j hij
    change Disjoint (d i) (d j)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · cases j with
      | zero => exact absurd hlt (Nat.not_lt_zero i)
      | succ k =>
        rw [Set.disjoint_left]
        intro x hxi hxj
        change x ∈ t (k + 1) \ t k at hxj
        exact hxj.2 (ht_mono (Nat.lt_succ_iff.mp hlt) (hd_sub i hxi))
    · cases i with
      | zero => exact absurd hlt (Nat.not_lt_zero j)
      | succ k =>
        rw [Set.disjoint_right]
        intro x hxj hxi
        change x ∈ t (k + 1) \ t k at hxi
        exact hxi.2 (ht_mono (Nat.lt_succ_iff.mp hlt) (hd_sub j hxj))
  have ht_union : ⋃ n, t n = ⋃ n, d n := by
    apply Subset.antisymm
    · intro x hx
      have hex : ∃ n, x ∈ t n := mem_iUnion.mp hx
      have hk : x ∈ t (Nat.find hex) := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨Nat.find hex, ?_⟩
      cases hkeq : Nat.find hex with
      | zero => simpa [d, hkeq] using hk
      | succ m =>
        have hlt : m < Nat.find hex := by rw [hkeq]; exact Nat.lt_succ_self m
        exact ⟨by simpa [hkeq] using hk, Nat.find_min hex hlt⟩
    · exact iUnion_mono hd_sub
  have hd_sum : ∀ N, ∑ n ∈ Finset.range (N + 1), μ (d n) = μ (t N) := by
    intro N
    induction N with
    | zero => simp [d]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change μ (t k) + μ (t (k + 1) \ t k) = μ (t (k + 1))
      rw [← measure_union disjoint_sdiff_self_right ((ht_meas (k + 1)).diff (ht_meas k)),
        union_diff_cancel (ht_mono (Nat.le_succ k))]
  calc μ (⋃ n, s n)
      ≤ μ (⋃ n, t n) := measure_mono (iUnion_mono hs_sub_t)
    _ = μ (⋃ n, d n) := by rw [ht_union]
    _ = ∑' n, μ (d n) := measure_iUnion hd_disj hd_meas
    _ = ⨆ N : ℕ, ∑ n ∈ Finset.range N, μ (d n) := ENNReal.tsum_eq_iSup_nat
    _ ≤ ⨆ n, μ (s n) := by
      refine iSup_le fun N => ?_
      cases N with
      | zero => simp
      | succ k =>
        rw [hd_sum k]
        exact (ht_le k).trans (le_iSup (fun n => μ (s n)) k)

private lemma le_measure_iInter_of_antitone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {K : ℕ → Set α} (hK_meas : ∀ n, MeasurableSet (K n)) (hK_anti : Antitone K)
    {r : ℝ≥0∞} (hr : ∀ n, r ≤ μ (K n)) :
    r ≤ μ (⋂ n, K n) := by
  have hadd : ∀ {E : Set α}, MeasurableSet E → μ E + μ Eᶜ = μ univ := fun hE => by
    rw [← measure_union disjoint_compl_right hE.compl, union_compl_self]
  have hmono : Monotone (fun n => (K n)ᶜ) := fun _ _ hij =>
    compl_subset_compl.mpr (hK_anti hij)
  have hcompl_iInter : μ (⋂ n, K n)ᶜ = ⨆ n, μ (K n)ᶜ := by
    rw [compl_iInter]
    exact measure_iUnion_eq_iSup_of_monotone hmono
  have hr_le_univ : r ≤ μ univ := (hr 0).trans (measure_mono (subset_univ _))
  have hr_ne_top : r ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μ univ) hr_le_univ
  have hsum : r + μ (⋂ n, K n)ᶜ ≤ μ (⋂ n, K n) + μ (⋂ n, K n)ᶜ := by
    rw [hadd (MeasurableSet.iInter hK_meas)]
    have hS_ne_top : μ (⋂ n, K n)ᶜ ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hr_ne_top, hS_ne_top⟩)
      (measure_ne_top μ univ)]
    rw [ENNReal.toReal_add hr_ne_top hS_ne_top]
    have hsub : μ (⋂ n, K n)ᶜ ≤ ENNReal.ofReal ((μ univ).toReal - r.toReal) := by
      rw [hcompl_iInter]
      refine iSup_le fun n => ?_
      have h1 : r + μ (K n)ᶜ ≤ μ univ := by
        calc r + μ (K n)ᶜ
            ≤ μ (K n) + μ (K n)ᶜ := by gcongr; exact hr n
          _ = μ univ := hadd (hK_meas n)
      have h2 := ENNReal.toReal_mono (measure_ne_top μ univ) h1
      rw [ENNReal.toReal_add hr_ne_top (measure_ne_top μ _)] at h2
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (K n)ᶜ)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hnonneg : 0 ≤ (μ univ).toReal - r.toReal :=
      sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top μ univ) hr_le_univ)
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub
    rw [ENNReal.toReal_ofReal hnonneg] at h3
    linarith
  exact (ENNReal.add_le_add_iff_right (measure_ne_top μ _)).mp hsum

private lemma exists_compact_subset_of_analyticSet
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {s : Set X} (hs : AnalyticSet s) {r : ℝ≥0∞} (hr : r < μ s) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ s ∧ r ≤ μ K := by
  classical
  rcases hs.eq_empty_or_exists_range with rfl | ⟨f, hf_cont, hf_range⟩
  · simp at hr
  let P : (ℕ → ℕ) → ℕ → Prop := fun t n =>
    r < μ (f '' {g : ℕ → ℕ | ∀ i < n, g i ≤ t i})
  have hP0 : P (fun _ => 0) 0 := by
    have hEq : f '' {g : ℕ → ℕ | ∀ i < 0, g i ≤ 0} = s := by
      rw [← hf_range]
      ext x
      simp
    change r < μ (f '' {g : ℕ → ℕ | ∀ i < 0, g i ≤ 0})
    rwa [hEq]
  have hstep : ∀ (t : ℕ → ℕ) (n : ℕ), P t n →
      ∃ k : ℕ, P (Function.update t n k) (n + 1) := by
    intro t n ht
    let U : ℕ → Set (ℕ → ℕ) := fun k =>
      {g : ℕ → ℕ | ∀ i < n + 1, g i ≤ Function.update t n k i}
    have hU_mono : Monotone U := by
      intro j k hjk g hg i hi
      by_cases hlt : i < n
      · have hne : i ≠ n := Nat.ne_of_lt hlt
        simpa [Function.update, hne] using hg i hi
      · have heq : i = n := by omega
        subst heq
        have hgi : g i ≤ j := by simpa [Function.update] using hg i hi
        simpa [Function.update] using hgi.trans hjk
    have hU_union : ⋃ k : ℕ, f '' U k = f '' {g : ℕ → ℕ | ∀ i < n, g i ≤ t i} := by
      rw [← image_iUnion]
      congr 1
      ext g
      simp only [mem_iUnion, mem_setOf_eq, U]
      constructor
      · rintro ⟨k, hk⟩ i hi
        have hne : i ≠ n := Nat.ne_of_lt hi
        simpa [Function.update, hne] using hk i (Nat.lt_succ_of_lt hi)
      · intro hg
        refine ⟨g n, fun i hi => ?_⟩
        by_cases hlt : i < n
        · have hne : i ≠ n := Nat.ne_of_lt hlt
          simpa [Function.update, hne] using hg i hlt
        · have heq : i = n := by omega
          subst heq
          simp [Function.update]
    have hmono : Monotone (fun k => f '' U k) := fun _ _ h => image_mono (hU_mono h)
    have hsup : r < ⨆ k : ℕ, μ (f '' U k) := by
      rw [← measure_iUnion_eq_iSup_of_monotone hmono, hU_union]
      exact ht
    exact lt_iSup_iff.mp hsup
  let aux : (n : ℕ) → {t : ℕ → ℕ // P t n} :=
    Nat.rec ⟨fun _ => 0, hP0⟩ fun n p =>
      ⟨Function.update p.1 n (Nat.find (hstep p.1 n p.2)), Nat.find_spec (hstep p.1 n p.2)⟩
  let a : ℕ → ℕ := fun n => (aux (n + 1)).1 n
  have haux_eq : ∀ n i, i < n → (aux n).1 i = a i := by
    intro n
    induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro i hi
      by_cases hlt : i < n
      · have hne : i ≠ n := Nat.ne_of_lt hlt
        change Function.update (aux n).1 n _ i = a i
        simpa [Function.update, hne] using ih i hlt
      · have heq : i = n := by omega
        subst heq
        rfl
  have ha_lt : ∀ n : ℕ, r < μ (f '' {g : ℕ → ℕ | ∀ i < n, g i ≤ a i}) := by
    intro n
    have hEq : {g : ℕ → ℕ | ∀ i < n, g i ≤ a i} = {g : ℕ → ℕ | ∀ i < n, g i ≤ (aux n).1 i} := by
      ext g
      constructor <;> intro hg i hi
      · rw [haux_eq n i hi]; exact hg i hi
      · rw [← haux_eq n i hi]; exact hg i hi
    rw [hEq]
    exact (aux n).2
  let C : Set (ℕ → ℕ) := Set.univ.pi fun i => Set.Iic (a i)
  have hC_compact : IsCompact C :=
    isCompact_univ_pi fun i =>
      (Finset.coe_Iic (a i) ▸ (Finset.Iic (a i)).finite_toSet).isCompact
  let K : Set X := f '' C
  refine ⟨K, hC_compact.image hf_cont, ?_, ?_⟩
  · rw [← hf_range]
    exact image_subset_range f C
  · let Kn : ℕ → Set X := fun n => closure (f '' {g : ℕ → ℕ | ∀ i < n, g i ≤ a i})
    have hKn_meas : ∀ n, MeasurableSet (Kn n) := fun _ => isClosed_closure.measurableSet
    have hKn_anti : Antitone Kn := fun m n hmn =>
      closure_mono (image_mono fun g hg i hi => hg i (lt_of_lt_of_le hi hmn))
    have hKn_ge : ∀ n, r ≤ μ (Kn n) := fun n =>
      (ha_lt n).le.trans (measure_mono subset_closure)
    have hr_le_inter : r ≤ μ (⋂ n, Kn n) :=
      le_measure_iInter_of_antitone hKn_meas hKn_anti hKn_ge
    refine hr_le_inter.trans (measure_mono ?_)
    intro x hx
    have hx_n : ∀ n : ℕ, ∃ g : ℕ → ℕ,
        (∀ i < n, g i ≤ a i) ∧ dist x (f g) < 1 / ((n : ℝ) + 1) := by
      intro n
      have hmem : x ∈ Kn n := mem_iInter.mp hx n
      obtain ⟨y, ⟨g, hg, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp hmem (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨g, hg, hdist⟩
    choose g hg_le hg_dist using hx_n
    let b : ℕ → ℕ := fun i => max (a i) ((Finset.range (i + 1)).sup fun n => g n i)
    let Bbox : Set (ℕ → ℕ) := Set.univ.pi fun i => Set.Iic (b i)
    have hBbox_compact : IsCompact Bbox :=
      isCompact_univ_pi fun i =>
        (Finset.coe_Iic (b i) ▸ (Finset.Iic (b i)).finite_toSet).isCompact
    have hg_mem : ∀ n, g n ∈ Bbox := by
      intro n i _
      change g n i ≤ b i
      by_cases hlt : i < n
      · exact (hg_le n i hlt).trans (le_max_left _ _)
      · have hle : n ≤ i := Nat.le_of_not_lt hlt
        have hmem_range : n ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        exact (Finset.le_sup (f := fun n => g n i) hmem_range).trans (le_max_right _ _)
    obtain ⟨g₀, -, φ, hφ_mono, hφ_tendsto⟩ := hBbox_compact.isSeqCompact hg_mem
    have hg₀_C : g₀ ∈ C := by
      intro i _
      change g₀ i ≤ a i
      have hcoord : Tendsto (fun k => g (φ k) i) atTop (𝓝 (g₀ i)) :=
        ((continuous_apply i).tendsto g₀).comp hφ_tendsto
      have hev : ∀ᶠ k in atTop, g (φ k) i ∈ Set.Iic (a i) := by
        refine eventually_atTop.mpr ⟨i + 1, fun k hk => ?_⟩
        have hlt : i < φ k := lt_of_lt_of_le (Nat.lt_succ_self i) (hk.trans (hφ_mono.id_le k))
        exact hg_le (φ k) i hlt
      exact (isClosed_discrete (Set.Iic (a i))).mem_of_tendsto hcoord hev
    have hfg₀_eq : f g₀ = x := by
      have h1 : Tendsto (fun k => f (g (φ k))) atTop (𝓝 (f g₀)) :=
        (hf_cont.tendsto g₀).comp hφ_tendsto
      have h2 : Tendsto (fun k => f (g (φ k))) atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun k hk => ?_⟩
        rw [dist_comm]
        have hle : (N : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
          have hNφ : N ≤ φ k := hk.trans (hφ_mono.id_le k)
          exact_mod_cast Nat.add_le_add_right hNφ 1
        calc dist x (f (g (φ k)))
            < 1 / ((φ k : ℝ) + 1) := hg_dist (φ k)
          _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle
          _ < ε := hN
      exact tendsto_nhds_unique h1 h2
    exact ⟨g₀, hg₀_C, hfg₀_eq⟩

private lemma analyticSet_nullMeasurableSet_of_isFiniteMeasure
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {s : Set X} (hs : AnalyticSet s) :
    NullMeasurableSet s μ := by
  have happrox : ∀ n : ℕ, ∃ K : Set X, IsCompact K ∧ K ⊆ s ∧
      μ s ≤ μ K + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    by_cases h0 : μ s = 0
    · exact ⟨∅, isCompact_empty, empty_subset s, by simp [h0]⟩
    · have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      have hlt : μ s - ENNReal.ofReal (1 / ((n : ℝ) + 1)) < μ s :=
        ENNReal.sub_lt_self (measure_ne_top μ s) h0 hpos.ne'
      obtain ⟨K, hKc, hKs, hKr⟩ := exists_compact_subset_of_analyticSet hs hlt
      exact ⟨K, hKc, hKs, tsub_le_iff_right.mp hKr⟩
  choose K hKc hKs hKbound using happrox
  let B : Set X := ⋃ n : ℕ, K n
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun n => (hKc n).measurableSet
  have hB_sub : B ⊆ s := iUnion_subset hKs
  have hle : μ s ≤ μ B := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top μ s) (measure_ne_top μ B)]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hKnB : μ (K n) ≤ μ B := measure_mono (subset_iUnion K n)
    have h1 : μ s ≤ μ B + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      (hKbound n).trans (by gcongr)
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ B, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top μ B) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h2
    linarith
  have hdiff : μ (s \ B) = 0 := by
    have hcar : μ (s ∩ B) + μ (s \ B) = μ s := measure_inter_add_diff s hB_meas
    rw [inter_eq_right.mpr hB_sub] at hcar
    have hle' : μ B + μ (s \ B) ≤ μ B + 0 := by
      rw [hcar, add_zero]
      exact hle
    exact le_antisymm ((ENNReal.add_le_add_iff_left (measure_ne_top μ B)).mp hle') zero_le
  refine ⟨B, hB_meas, ae_iff.mpr ?_⟩
  refine measure_mono_null (fun x hx => ?_) hdiff
  by_contra hnot
  apply hx
  constructor
  · intro hxs
    by_contra hxB
    exact hnot ⟨hxs, hxB⟩
  · intro hxB
    exact hB_sub hxB

private lemma analyticSet_nullMeasurableSet_pi {s : Set (Fin m → Fin k → ℝ)} (hs : AnalyticSet s) :
    NullMeasurableSet s (volume : Measure (Fin m → Fin k → ℝ)) := by
  let U : ℕ → Set (Fin m → Fin k → ℝ) := spanningSets (volume : Measure (Fin m → Fin k → ℝ))
  have hU_meas : ∀ n, MeasurableSet (U n) := measurableSet_spanningSets _
  have hU_fin : ∀ n, (volume : Measure (Fin m → Fin k → ℝ)) (U n) < ⊤ :=
    measure_spanningSets_lt_top _
  have hU_univ : ⋃ n, U n = univ := iUnion_spanningSets _
  have hnm : ∀ n, NullMeasurableSet s
      ((volume : Measure (Fin m → Fin k → ℝ)).restrict (U n)) := by
    intro n
    haveI : IsFiniteMeasure ((volume : Measure (Fin m → Fin k → ℝ)).restrict (U n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin n⟩
    exact analyticSet_nullMeasurableSet_of_isFiniteMeasure hs
  choose B hB_meas hB_ae using hnm
  let E : Set (Fin m → Fin k → ℝ) := ⋃ n, B n ∩ U n
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun n => (hB_meas n).inter (hU_meas n)
  refine ⟨E, hE_meas, ae_iff.mpr ?_⟩
  have hnull : (volume : Measure (Fin m → Fin k → ℝ))
      (⋃ n, {A | ¬ (A ∈ s ↔ A ∈ B n)} ∩ U n) = 0 := by
    refine measure_iUnion_null fun n => ?_
    rw [← Measure.restrict_apply' (hU_meas n)]
    exact ae_iff.mp (hB_ae n)
  refine measure_mono_null (fun A hA => ?_) hnull
  by_contra hnot
  apply hA
  have hforall : ∀ n, A ∈ U n → (A ∈ s ↔ A ∈ B n) := by
    intro n hAn
    by_contra hne
    exact hnot (mem_iUnion.mpr ⟨n, hne, hAn⟩)
  constructor
  · intro hAs
    have hmem : A ∈ ⋃ n, U n := by rw [hU_univ]; trivial
    obtain ⟨n, hAn⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨n, (hforall n hAn).mp hAs, hAn⟩
  · intro hAE
    obtain ⟨n, hABn, hAn⟩ := mem_iUnion.mp hAE
    exact (hforall n hAn).mpr hABn

private lemma analyticSet_nullMeasurableSet_mat {s : Set (Mat k m)} (hs : AnalyticSet s) :
    NullMeasurableSet s (volume : Measure (Mat k m)) :=
  analyticSet_nullMeasurableSet_pi (k := k) (m := m) hs

private lemma analyticMeasurableSet_nullMeasurableSet_mat {s : Set (Mat k m)}
    (hs : @MeasurableSet (Mat k m) (analyticMeasurableSpace (Mat k m)) s) :
    NullMeasurableSet s (volume : Measure (Mat k m)) := by
  induction hs with
  | basic u hu => exact analyticSet_nullMeasurableSet_mat hu
  | empty => exact MeasurableSet.empty.nullMeasurableSet
  | compl u _ ih => exact ih.compl
  | iUnion f _ ih => exact NullMeasurableSet.iUnion ih

private lemma exists_borel_eq_ae_of_analyticallyMeasurable
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [Nonempty Y]
    {φ : Mat k m → Y} (hφ : AnalyticallyMeasurable φ) :
    ∃ (ψ : Mat k m → Y) (M : Set (Mat k m)),
      @Measurable (Mat k m) Y _ (borel Y) ψ ∧
      MeasurableSet M ∧
      (volume : Measure (Mat k m)) M = 0 ∧
      ∀ A ∉ M, ψ A = φ A := by
  classical
  obtain ⟨b, hb_count, -, hb_basis⟩ := TopologicalSpace.exists_countable_basis Y
  haveI : Countable b := hb_count.to_subtype
  have hnm : ∀ u : b, NullMeasurableSet (φ ⁻¹' u.1) (volume : Measure (Mat k m)) := by
    intro u
    have hu_borel : @MeasurableSet Y (borel Y) u.1 :=
      MeasurableSpace.measurableSet_generateFrom (hb_basis.isOpen u.2)
    exact analyticMeasurableSet_nullMeasurableSet_mat (hφ hu_borel)
  choose E hE_meas hE_ae using hnm
  let N : Set (Mat k m) := ⋃ u : b, {A | ¬ (A ∈ φ ⁻¹' u.1 ↔ A ∈ E u)}
  have hN_zero : (volume : Measure (Mat k m)) N = 0 :=
    measure_iUnion_null fun u => ae_iff.mp (hE_ae u)
  let M : Set (Mat k m) := toMeasurable (volume : Measure (Mat k m)) N
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ N
  have hNM : N ⊆ M := subset_toMeasurable _ N
  have hM_zero : (volume : Measure (Mat k m)) M = 0 :=
    (measure_toMeasurable N).trans hN_zero
  let y₀ : Y := Classical.arbitrary Y
  let ψ : Mat k m → Y := fun A => if A ∈ M then y₀ else φ A
  refine ⟨ψ, M, ?_, hM_meas, hM_zero, fun A hA => if_neg hA⟩
  have hψ_basis : ∀ u : b, MeasurableSet (ψ ⁻¹' u.1) := by
    intro u
    by_cases hy : y₀ ∈ u.1
    · have hEq : ψ ⁻¹' u.1 = M ∪ (Mᶜ ∩ E u) := by
        ext A
        by_cases hA : A ∈ M
        · simp [ψ, hA, hy]
        · have hnotN : A ∉ N := fun h => hA (hNM h)
          have hiff : φ A ∈ u.1 ↔ A ∈ E u := by
            by_contra h
            exact hnotN (mem_iUnion.mpr ⟨u, h⟩)
          simp [ψ, hA, hiff]
      rw [hEq]
      exact hM_meas.union (hM_meas.compl.inter (hE_meas u))
    · have hEq : ψ ⁻¹' u.1 = Mᶜ ∩ E u := by
        ext A
        by_cases hA : A ∈ M
        · simp [ψ, hA, hy]
        · have hnotN : A ∉ N := fun h => hA (hNM h)
          have hiff : φ A ∈ u.1 ↔ A ∈ E u := by
            by_contra h
            exact hnotN (mem_iUnion.mpr ⟨u, h⟩)
          simp [ψ, hA, hiff]
      rw [hEq]
      exact hM_meas.compl.inter (hE_meas u)
  refine measurable_generateFrom fun V hV => ?_
  have hV_eq : V = ⋃ u : {u : b // u.1 ⊆ V}, u.1.1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, hub, hyu, huV⟩ := hb_basis.exists_subset_of_mem_open hy hV
      exact mem_iUnion.mpr ⟨⟨⟨u, hub⟩, huV⟩, hyu⟩
    · intro hy
      obtain ⟨⟨u, huV⟩, hyu⟩ := mem_iUnion.mp hy
      exact huV hyu
  rw [hV_eq, preimage_iUnion]
  exact MeasurableSet.iUnion fun u => hψ_basis u.1

private lemma continuous_integral_prob {K : Set (Z k m)}
    (f : BoundedContinuousFunction K ℝ) :
    Continuous (fun ν : ProbabilityMeasure K => ∫ x, f x ∂(ν : Measure K)) := by
  rw [continuous_iff_continuousAt]
  intro ν
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_id : Tendsto id (𝓝 ν) (𝓝 ν))) f

private lemma measurable_toMeasure_borel {K : Set (Z k m)} (_hK : IsCompact K) :
    @Measurable (ProbabilityMeasure K) (Measure K) (borel (ProbabilityMeasure K)) _
      (fun ν => (ν : Measure K)) := by
  letI : MeasurableSpace (ProbabilityMeasure K) := borel (ProbabilityMeasure K)
  haveI : BorelSpace (ProbabilityMeasure K) := ⟨rfl⟩
  have hgen : (inferInstance : MeasurableSpace K) =
      MeasurableSpace.generateFrom {F : Set K | IsClosed F} := by
    rw [BorelSpace.measurable_eq (α := K)]
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le fun U hU => ?_
      have hUc : MeasurableSet[MeasurableSpace.generateFrom {F : Set K | IsClosed F}] Uᶜ :=
        MeasurableSpace.measurableSet_generateFrom hU.isClosed_compl
      simpa using hUc.compl
    · refine MeasurableSpace.generateFrom_le fun F hF => ?_
      have hFc : MeasurableSet[borel K] Fᶜ :=
        MeasurableSpace.measurableSet_generateFrom hF.isOpen_compl
      simpa using hFc.compl
  have hpi : IsPiSystem {F : Set K | IsClosed F} := fun _ h1 _ h2 _ => h1.inter h2
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen hpi fun F hF => ?_
  have hF_closed : IsClosed F := hF
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp only [measure_empty]
    exact measurable_const
  · let g : ℕ → K → ℝ := fun n x => max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x F)
    have hg_cont : ∀ n, Continuous (g n) := fun n =>
      continuous_const.max (continuous_const.sub
        (continuous_const.mul (Metric.continuous_infDist_pt F)))
    have hg_nonneg : ∀ n x, 0 ≤ g n x := fun n x => le_max_left _ _
    have hg_le_one : ∀ n x, g n x ≤ 1 := fun n x =>
      max_le zero_le_one (sub_le_self 1 (mul_nonneg (by positivity) Metric.infDist_nonneg))
    let G : ℕ → BoundedContinuousFunction K ℝ := fun n =>
      BoundedContinuousFunction.mkOfBound ⟨g n, hg_cont n⟩ 1 fun x y => by
        rw [Real.dist_eq]
        change |g n x - g n y| ≤ 1
        rw [abs_sub_le_iff]
        have hx0 := hg_nonneg n x
        have hx1 := hg_le_one n x
        have hy0 := hg_nonneg n y
        have hy1 := hg_le_one n y
        constructor <;> linarith
    have hmeas_n : ∀ n : ℕ, Measurable (fun ν : ProbabilityMeasure K =>
        ENNReal.ofReal (∫ x, G n x ∂(ν : Measure K))) := fun n =>
      (ENNReal.continuous_ofReal.comp (continuous_integral_prob (G n))).measurable
    have hEq : (fun ν : ProbabilityMeasure K => (ν : Measure K) F) =
        fun ν : ProbabilityMeasure K => ⨅ n : ℕ, ENNReal.ofReal (∫ x, G n x ∂(ν : Measure K)) := by
      ext ν
      have hG_int : ∀ n, Integrable (fun x => G n x) (ν : Measure K) := fun n =>
        Integrable.of_bound (G n).continuous.aestronglyMeasurable 1
          (Eventually.of_forall fun x => by
            change ‖g n x‖ ≤ 1
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg n x)]
            exact hg_le_one n x)
      have hof_eq : ∀ n, ENNReal.ofReal (∫ x, G n x ∂(ν : Measure K)) =
          ∫⁻ x, ENNReal.ofReal (g n x) ∂(ν : Measure K) := fun n =>
        ofReal_integral_eq_lintegral_ofReal (hG_int n) (Eventually.of_forall (hg_nonneg n))
      simp_rw [hof_eq]
      apply le_antisymm
      · refine le_iInf fun n => ?_
        rw [← lintegral_indicator_one hF_closed.measurableSet]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ F
        · simp [Set.indicator, hx, g, Metric.infDist_zero_of_mem hx]
        · simp [Set.indicator, hx]
      · let U : ℕ → Set K := fun n => {x : K | Metric.infDist x F < 1 / ((n : ℝ) + 1)}
        have hU_meas : ∀ n, MeasurableSet (U n) := fun n =>
          (isOpen_lt (Metric.continuous_infDist_pt F) continuous_const).measurableSet
        have hU_anti : Antitone U := by
          intro i j hij x hx
          have hle : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
          exact lt_of_lt_of_le hx (one_div_le_one_div_of_le (by positivity) hle)
        have hU_inter : ⋂ n, U n = F := by
          ext x
          simp only [mem_iInter, mem_setOf_eq, U]
          constructor
          · intro hx
            have h0 : Metric.infDist x F = 0 := by
              refine le_antisymm ?_ Metric.infDist_nonneg
              refine le_of_forall_pos_le_add fun ε hε => ?_
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
              linarith [hx n]
            rw [← hF_closed.closure_eq]
            exact (Metric.mem_closure_iff_infDist_zero hFne).mpr h0
          · intro hx n
            rw [Metric.infDist_zero_of_mem hx]
            positivity
        have hle_U : ∀ n, ∫⁻ x, ENNReal.ofReal (g n x) ∂(ν : Measure K) ≤
            (ν : Measure K) (U n) := by
          intro n
          rw [← lintegral_indicator_one (hU_meas n)]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ U n
          · simp only [Set.indicator, if_pos hx, Pi.one_apply]
            simpa using ENNReal.ofReal_le_ofReal (hg_le_one n x)
          · simp only [Set.indicator, if_neg hx]
            have hge : 1 / ((n : ℝ) + 1) ≤ Metric.infDist x F := not_lt.mp hx
            have hmul : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x F := by
              rw [mul_comm]
              exact (div_le_iff₀ (by positivity)).mp hge
            have hg0 : g n x = 0 := max_eq_left (by linarith)
            simp [hg0]
        have hr_le : ∀ n, (⨅ k : ℕ, ∫⁻ x, ENNReal.ofReal (g k x) ∂(ν : Measure K)) ≤
            (ν : Measure K) (U n) := fun n => (iInf_le _ n).trans (hle_U n)
        rw [← hU_inter]
        exact le_measure_iInter_of_antitone hU_meas hU_anti hr_le
    rw [hEq]
    exact Measurable.iInf hmeas_n

/-- Measurable selection of test measures (Frostman's lemma and Jankov--von Neumann). -/
theorem selection {K : Set (Z k m)} (hK : IsCompact K) {s b : ℝ} (hs : 0 < s)
    (hbad : ¬ ∀ᵐ A ∂(volume.restrict (box k m b)), dimH (sing A K) ≤ ENNReal.ofReal s) :
    ∃ σ : ProbabilityTheory.Kernel (Mat k m) (Z k m),
      (∀ A, σ A univ ≤ 1) ∧ (∀ A, Frost (σ A) s 1) ∧
      (∀ A, ∃ F, IsCompact F ∧ F ⊆ sing A K ∧ σ A Fᶜ = 0) ∧
      (∀ A, A ∉ box k m b → σ A = 0) ∧ 0 < volume {A | σ A ≠ 0} := by
  classical
  let Y := (ℕ → ℕ) × ProbabilityMeasure K
  haveI : PolishSpace (Mat k m) := polishSpace_Mat k m
  haveI : PolishSpace (ProbabilityMeasure K) := polishSpace_probabilityMeasure hK
  haveI : PolishSpace Y := inferInstance
  let R : Set (Mat k m × Y) := Rel K s b
  let Pr : Set (Mat k m) := Prod.fst '' R
  have hR_closed : IsClosed R := isClosed_Rel hK s b
  have hR_an : AnalyticSet R := isClosed_analyticSet hR_closed
  have hPr_an : AnalyticSet Pr := hR_an.image_of_continuous continuous_fst
  let S : Set (Mat k m) := {A | A ∈ box k m b ∧ ENNReal.ofReal s < dimH (sing A K)}
  have hS_pos : 0 < (volume : Measure (Mat k m)) S := by
    rw [pos_iff_ne_zero]
    intro h0
    apply hbad
    rw [ae_iff, Measure.restrict_apply' (isClosed_box k m b).measurableSet]
    have hEq : {A : Mat k m | ¬ dimH (sing A K) ≤ ENNReal.ofReal s} ∩ box k m b = S := by
      ext A
      simp [S, and_comm]
    rw [hEq]
    exact h0
  have hS_sub : S ⊆ Pr := by
    intro A ⟨hA_box, hA_dim⟩
    obtain ⟨y, hy⟩ := exists_mem_Rel hK hs hA_box hA_dim
    exact ⟨(A, y), hy, rfl⟩
  have hPr_pos : 0 < (volume : Measure (Mat k m)) Pr :=
    lt_of_lt_of_le hS_pos (measure_mono hS_sub)
  have hPr_ne : Pr.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hPr_pos
    exact lt_irrefl 0 hPr_pos
  have hR_ne : R.Nonempty := by
    obtain ⟨_, p, hp, _⟩ := hPr_ne
    exact ⟨p, hp⟩
  haveI : Nonempty Y := ⟨hR_ne.some.2⟩
  obtain ⟨φ, hφ_an, hφ_sel⟩ := jankov_von_neumann R hR_an hR_ne
  obtain ⟨ψ, M, hψ_borel, hM_meas, hM_zero, hψ_eq⟩ :=
    exists_borel_eq_ae_of_analyticallyMeasurable hφ_an
  have hPr_nm : NullMeasurableSet Pr (volume : Measure (Mat k m)) :=
    analyticSet_nullMeasurableSet_mat hPr_an
  obtain ⟨B₀, hB₀_meas, hB₀_ae⟩ := hPr_nm
  have hB₀_diff_zero : (volume : Measure (Mat k m)) (B₀ \ Pr) = 0 := by
    refine measure_mono_null (fun A hA => ?_) (ae_iff.mp hB₀_ae)
    intro hEq
    exact hA.2 (hEq.mpr hA.1)
  let N₁ : Set (Mat k m) := toMeasurable (volume : Measure (Mat k m)) (B₀ \ Pr)
  have hN₁_meas : MeasurableSet N₁ := measurableSet_toMeasurable _ _
  have hN₁_sub : B₀ \ Pr ⊆ N₁ := subset_toMeasurable _ _
  have hN₁_zero : (volume : Measure (Mat k m)) N₁ = 0 :=
    (measure_toMeasurable _).trans hB₀_diff_zero
  let B : Set (Mat k m) := (B₀ \ N₁) \ M
  have hB_meas : MeasurableSet B := (hB₀_meas.diff hN₁_meas).diff hM_meas
  have hB_rel : ∀ A ∈ B, (A, ψ A) ∈ R := by
    intro A hA
    have hA_B₀ : A ∈ B₀ := hA.1.1
    have hA_notN₁ : A ∉ N₁ := hA.1.2
    have hA_notM : A ∉ M := hA.2
    have hA_Pr : A ∈ Pr := by
      by_contra hnotPr
      exact hA_notN₁ (hN₁_sub ⟨hA_B₀, hnotPr⟩)
    rw [hψ_eq A hA_notM]
    exact hφ_sel A hA_Pr
  have hB_pos : 0 < (volume : Measure (Mat k m)) B := by
    have hB₀_pos : 0 < (volume : Measure (Mat k m)) B₀ := by
      rw [← measure_congr hB₀_ae]
      exact hPr_pos
    have hB₀_sub : B₀ ⊆ B ∪ N₁ ∪ M := by
      intro A hA
      by_cases hM : A ∈ M
      · exact Or.inr hM
      · by_cases hN : A ∈ N₁
        · exact Or.inl (Or.inr hN)
        · exact Or.inl (Or.inl ⟨⟨hA, hN⟩, hM⟩)
    have hle : (volume : Measure (Mat k m)) B₀ ≤ (volume : Measure (Mat k m)) B := by
      calc (volume : Measure (Mat k m)) B₀
          ≤ (volume : Measure (Mat k m)) (B ∪ N₁ ∪ M) := measure_mono hB₀_sub
        _ ≤ (volume : Measure (Mat k m)) (B ∪ N₁) + (volume : Measure (Mat k m)) M :=
            measure_union_le _ _
        _ ≤ (volume : Measure (Mat k m)) B + (volume : Measure (Mat k m)) N₁ +
              (volume : Measure (Mat k m)) M := by
            gcongr
            exact measure_union_le _ _
        _ = (volume : Measure (Mat k m)) B := by
            simp [hN₁_zero, hM_zero]
    exact lt_of_lt_of_le hB₀_pos hle
  let c : Mat k m → ℕ := fun A => max 1 ((ψ A).1 0)
  let w : Mat k m → ℝ≥0∞ := fun A => ((c A : ℝ≥0∞)⁻¹)
  let μ_push : Mat k m → Measure (Z k m) := fun A => ((ψ A).2 : Measure K).map Subtype.val
  let σ_fun : Mat k m → Measure (Z k m) := fun A => if A ∈ B then w A • μ_push A else 0
  have hc_meas : Measurable c := by
    have hcont : Continuous (fun y : Y => max 1 (y.1 0)) := by
      have h1 : Continuous (fun y : Y => y.1 0) := (continuous_apply 0).comp continuous_fst
      exact (continuous_of_discreteTopology (f := fun n : ℕ => max 1 n)).comp h1
    have hmb : @Measurable (Mat k m) ℕ _ (borel ℕ) c :=
      hcont.borel_borel_measurable.comp hψ_borel
    rwa [← BorelSpace.measurable_eq (α := ℕ)] at hmb
  have hw_meas : Measurable w :=
    (measurable_of_countable fun n : ℕ => ((n : ℝ≥0∞)⁻¹)).comp hc_meas
  have hμ_meas : Measurable μ_push := by
    have hν : Measurable (fun A : Mat k m => ((ψ A).2 : Measure K)) :=
      (measurable_toMeasure_borel hK).comp (continuous_snd.borel_borel_measurable.comp hψ_borel)
    exact (Measure.measurable_map (Subtype.val : K → Z k m) continuous_subtype_val.measurable).comp hν
  have hsmul_meas : Measurable (fun A => w A • μ_push A) := by
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have hEq : (fun A => (w A • μ_push A) t) = fun A => w A * μ_push A t := by
      ext A
      simp [Measure.smul_apply, smul_eq_mul]
    rw [hEq]
    exact hw_meas.mul ((Measure.measurable_coe ht).comp hμ_meas)
  have hσ_meas : Measurable σ_fun := Measurable.ite hB_meas hsmul_meas measurable_const
  let σ : ProbabilityTheory.Kernel (Mat k m) (Z k m) := ⟨σ_fun, hσ_meas⟩
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    show σ_fun A univ ≤ 1
    by_cases hA : A ∈ B
    · simp only [σ_fun, if_pos hA, Measure.smul_apply, smul_eq_mul, μ_push, w]
      rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
        preimage_univ, measure_univ, mul_one]
      have hc1 : (1 : ℝ≥0∞) ≤ (c A : ℝ≥0∞) := by
        exact_mod_cast le_max_left 1 ((ψ A).1 0)
      exact ENNReal.inv_le_one.mpr hc1
    · simp [σ_fun, hA]
  · intro A x r hr
    show σ_fun A (Metric.closedBall x r) ≤ ENNReal.ofReal (1 * r ^ s)
    by_cases hA : A ∈ B
    · have hrel := hB_rel A hA
      have hball : μ_push A (Metric.closedBall x r) ≤
          ENNReal.ofReal (((ψ A).1 0 : ℝ) * r ^ s) := hrel.2.1 x r hr
      have hc_ge1 : 1 ≤ c A := le_max_left 1 ((ψ A).1 0)
      have hq_le : (ψ A).1 0 ≤ c A := le_max_right 1 ((ψ A).1 0)
      have hc_ne0 : (c A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc_ne_top : (c A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (c A)
      have hof : ENNReal.ofReal (((ψ A).1 0 : ℝ) * r ^ s) ≤
          ENNReal.ofReal ((c A : ℝ) * r ^ s) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq_le) (Real.rpow_nonneg hr.le s))
      simp only [σ_fun, if_pos hA, Measure.smul_apply, smul_eq_mul, w]
      calc (c A : ℝ≥0∞)⁻¹ * μ_push A (Metric.closedBall x r)
          ≤ (c A : ℝ≥0∞)⁻¹ * ENNReal.ofReal (((ψ A).1 0 : ℝ) * r ^ s) := by gcongr
        _ ≤ (c A : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((c A : ℝ) * r ^ s) := by gcongr
        _ = (c A : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (c A : ℝ) * ENNReal.ofReal (r ^ s)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg (c A))]
        _ = ((c A : ℝ≥0∞)⁻¹ * (c A : ℝ≥0∞)) * ENNReal.ofReal (r ^ s) := by
            rw [ENNReal.ofReal_natCast, mul_assoc]
        _ = ENNReal.ofReal (1 * r ^ s) := by
            rw [ENNReal.inv_mul_cancel hc_ne0 hc_ne_top, one_mul, one_mul]
    · simp [σ_fun, hA]
  · intro A
    by_cases hA : A ∈ B
    · have hrel := hB_rel A hA
      obtain ⟨hFc, hFs⟩ := isCompact_Fq hK A (ψ A).1
      refine ⟨Fq A K (ψ A).1, hFc, hFs, ?_⟩
      show σ_fun A (Fq A K (ψ A).1)ᶜ = 0
      simp only [σ_fun, if_pos hA, Measure.smul_apply, smul_eq_mul, μ_push]
      rw [hrel.2.2, mul_zero]
    · refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
      show σ_fun A ∅ᶜ = 0
      simp [σ_fun, hA]
  · intro A hA
    have hnotB : A ∉ B := fun hB => hA (hB_rel A hB).1
    show σ_fun A = 0
    simp [σ_fun, hnotB]
  · have hB_sub : B ⊆ {A | σ A ≠ 0} := by
      intro A hA hzero
      have huniv : σ_fun A univ = 0 := by
        change σ A univ = 0
        rw [hzero]
        simp
      simp only [σ_fun, if_pos hA, Measure.smul_apply, smul_eq_mul, μ_push, w] at huniv
      rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
        preimage_univ, measure_univ, mul_one] at huniv
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (c A)) huniv
    exact lt_of_lt_of_le hB_pos (measure_mono hB_sub)

end KPlane
