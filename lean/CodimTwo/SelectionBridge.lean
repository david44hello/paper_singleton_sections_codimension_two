-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.PermTransfer
public import KPlaneVisibility.Selection
public import SingletonRect.Defs

/-!
# Shared Grassmannian-to-`SingletonFamily` reduction (`SelectionBridge`)

Packages `KPlane.perm_transfer` and `KPlane.selection` into a single zero-gap reduction:
to prove `dim_H S_V(K) ≤ s` for almost every `V ∈ G(k+2, k)` and every compact `K ⊆ ℝ^{k+2}`,
it suffices to rule out a `SingletonFamily k s K'` with positive total `jointLaw` mass.

Used by Theorems 1.1(a), 1.1(b), 1.4, 1.5, and Part VI `scale:three`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace CodimTwo

open KPlane SingletonRect

/-- Shared reduction from `∀ᵐ V ∂grassmannian (k+2) k, dimH (singletonSection K V.1) ≤ s`
to ruling out a nonzero `SingletonFamily k s K'` (with `b = 1, Cmass = 1, Cfrost = 1`). -/
theorem ae_dimH_le_of_no_nonzero_singletonFamily {k : ℕ} {s : ℝ} (hs : 0 < s)
    (hno : ∀ (K' : Set (Z k 2)) (fam : SingletonFamily k s K'),
      0 < (@jointLaw k 2 fam.σ fam.hSFin) univ → False)
    (K : Set (E (k + 2))) (hK : IsCompact K) :
    ∀ᵐ V ∂grassmannian (k + 2) k (Nat.le_add_right k 2),
      dimH (singletonSection K V.1) ≤ ENNReal.ofReal s := by
  refine perm_transfer k 2 K (ENNReal.ofReal s) fun π ↦ ?_
  set K' : Set (Z k 2) := glue k 2 ⁻¹' (permE π '' K)
  have hK' : IsCompact K' := by
    have h := (hK.image (permE π).continuous).image (glue k 2).symm.continuous
    rwa [(glue k 2).symm.image_eq_preimage_symm] at h
  by_contra hbad
  obtain ⟨σ, hσ1, hσf, hσs, hσ0, hσpos⟩ := KPlane.selection (b := 1) hK' hs hbad
  have hfinK : IsFiniteKernel σ := ⟨1, ENNReal.one_lt_top, hσ1⟩
  have hSFin : IsSFiniteKernel σ := inferInstance
  have hsupp : ∀ A, σ A K'ᶜ = 0 := by
    intro A
    obtain ⟨F, _, hFsub, hF0⟩ := hσs A
    have hsub : K'ᶜ ⊆ Fᶜ := compl_subset_compl.mpr (hFsub.trans fun x hx ↦ hx.1)
    exact measure_mono_null hsub hF0
  have hbox_comp : IsCompact (box k 2 1) := by
    have hEq : box k 2 1 =
        Set.pi Set.univ fun _ : Fin 2 ↦ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1 := by
      ext A
      exact ⟨fun h i _ j _ ↦ abs_le.mp (h i j), fun h i j ↦ abs_le.mpr (h i (mem_univ _) j (mem_univ _))⟩
    rw [hEq]
    exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsing : ∀ᵐ p ∂(@jointLaw k 2 σ hSFin), p.2 ∈ sing p.1 K' := by
    have h1 : ∀ A, ∀ᵐ x ∂(σ A), x ∈ sing A K' := by
      intro A
      obtain ⟨F, _, hFsub, hF0⟩ := hσs A
      rw [ae_iff]
      exact measure_mono_null (compl_subset_compl.mpr hFsub) hF0
    have hPA_cont : Continuous (fun q : Mat k 2 × Z k 2 ↦ PA q.1 q.2) := by
      unfold PA
      refine (continuous_snd.comp continuous_snd).sub ?_
      change Continuous fun q : Mat k 2 × Z k 2 ↦
        (WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ j : Fin k, q.1 i j * q.2.1 j) : E 2)
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fun_prop
    let BadSet (n : ℕ) : Set ((Mat k 2 × Z k 2) × Z k 2) :=
      ((box k 2 1 ×ˢ K') ×ˢ K') ∩
        {r | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖r.1.2 - r.2‖ ∧ PA r.1.1 r.1.2 = PA r.1.1 r.2}
    let Bad (n : ℕ) : Set (Mat k 2 × Z k 2) := Prod.fst '' BadSet n
    have hBad_comp : ∀ n : ℕ, IsCompact (Bad n) := by
      intro n
      have hcl : IsClosed {r : (Mat k 2 × Z k 2) × Z k 2 |
          (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖r.1.2 - r.2‖ ∧ PA r.1.1 r.1.2 = PA r.1.1 r.2} :=
        (isClosed_le continuous_const ((continuous_snd.comp continuous_fst).sub continuous_snd).norm).inter
          (isClosed_eq (hPA_cont.comp continuous_fst)
            (hPA_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
      exact (((hbox_comp.prod hK').prod hK').inter_right hcl).image continuous_fst
    let T : Set (Mat k 2 × Z k 2) :=
      ((box k 2 1)ᶜ ×ˢ univ) ∪ (univ ×ˢ K'ᶜ) ∪ ⋃ n : ℕ, Bad n
    have hT_meas : MeasurableSet T :=
      ((hbox_comp.isClosed.measurableSet.compl.prod MeasurableSet.univ).union
        (MeasurableSet.univ.prod hK'.isClosed.measurableSet.compl)).union
        (MeasurableSet.iUnion fun n ↦ (hBad_comp n).isClosed.measurableSet)
    have hsub : {p : Mat k 2 × Z k 2 | p.2 ∉ sing p.1 K'} ⊆ T := by
      rintro ⟨A, x⟩ hx
      by_cases hA : A ∈ box k 2 1
      · by_cases hxK : x ∈ K'
        · right
          have hex : ∃ w ∈ K', PA A w = PA A x ∧ w ≠ x := by
            by_contra hall
            push Not at hall
            exact hx ⟨hxK, fun w hwK hpw ↦ hall w hwK hpw⟩
          rcases hex with ⟨w, hwK, hpw, hne⟩
          have hpos : 0 < ‖x - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
          exact mem_iUnion.mpr ⟨n, ((A, x), w), ⟨⟨⟨hA, hxK⟩, hwK⟩, hn.le, hpw.symm⟩, rfl⟩
        · exact Or.inl (Or.inr ⟨mem_univ _, hxK⟩)
      · exact Or.inl (Or.inl ⟨hA, mem_univ _⟩)
    rw [ae_iff]
    refine measure_mono_null hsub ?_
    change ((volume : Measure (Mat k 2)).compProd σ) T = 0
    rw [Measure.compProd_apply hT_meas]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hT_meas)).mpr ?_
    refine ae_of_all _ fun A ↦ ?_
    by_cases hA : A ∈ box k 2 1
    · have hslice : Prod.mk A ⁻¹' T ⊆ (sing A K')ᶜ := by
        rintro x ((⟨hnotA, _⟩ | ⟨_, hxnotK⟩) | hxBad) hxs
        · exact hnotA hA
        · exact hxnotK hxs.1
        · rcases mem_iUnion.mp hxBad with ⟨n, ⟨⟨A', x'⟩, w⟩, ⟨⟨⟨_, _⟩, hwK⟩, hdist, hpw⟩, heq⟩
          have hAeq : A' = A := congrArg Prod.fst heq
          have hxeq : x' = x := congrArg Prod.snd heq
          rw [hAeq, hxeq] at hdist hpw
          have hwx : w = x := hxs.2 w hwK hpw.symm
          rw [hwx, sub_self, norm_zero] at hdist
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      exact measure_mono_null hslice (ae_iff.mp (h1 A))
    · simp [hσ0 A hA]
  let fam : SingletonFamily k s K' := {
    b := 1
    hb := by norm_num
    Cmass := 1
    hCmass := by norm_num
    Cfrost := 1
    hCfrost := by norm_num
    hK := hK'
    σ := σ
    hSFin := hSFin
    hsupp := hsupp
    hmass := fun A ↦ by simpa using hσ1 A
    hzero := hσ0
    hfrost := fun A x r hr _ ↦ by simpa using hσf A x r hr
    hsing := hsing
  }
  have hpos : 0 < (@jointLaw k 2 fam.σ fam.hSFin) univ := by
    change 0 < ((volume : Measure (Mat k 2)).compProd σ) univ
    rw [Measure.compProd_apply MeasurableSet.univ]
    have hne : (∫⁻ A, σ A univ ∂volume) ≠ 0 := by
      intro h0
      have hae0 : ∀ᵐ A : Mat k 2 ∂volume, σ A univ = 0 :=
        (lintegral_eq_zero_iff (Kernel.measurable_coe σ MeasurableSet.univ)).mp h0
      have hsub : {A : Mat k 2 | σ A ≠ 0} ⊆ {A : Mat k 2 | ¬ σ A univ = 0} := by
        intro A hAne hAu
        exact hAne (Measure.measure_univ_eq_zero.mp hAu)
      exact hσpos.ne' (measure_mono_null hsub (ae_iff.mp hae0))
    exact pos_iff_ne_zero.mpr hne
  exact hno K' fam hpos

end CodimTwo
