-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Defs
public import CodimTwo.Kakeya.Defs
public import SingletonRect.Defs
public import KPlaneVisibility.Defs
import CodimTwo.Paper.Statements
import CodimTwo.Kakeya.AnnulusGain
import CodimTwo.Part5Four.KakangMatching
import SingletonRect.Prop21Matching
import SingletonRect.Prop31Rectangle
import SingletonRect.FlagReduction

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace CodimTwo.Registry

open KPlane SingletonRect CodimTwo CodimTwo.Kakeya

/-- Theorem 1.2 (`thm:uniform`, unconditional). -/
theorem theorem_1_2 {m : ℕ} (hm : 2 ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k : ℕ} (_hk : 1 ≤ k) (K : Set (E (k + m))), IsCompact K →
      ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m),
        dimH (singletonSection K V.1) ≤ ENNReal.ofReal (2 * (m : ℝ) - ε) :=
  CodimTwo.Paper.theorem_1_2 hm

/-- Theorem 1.3 (`kak:density`, conditional on `KakeyaMaximal3D`). -/
theorem theorem_1_3 (hKM : KakeyaMaximal3D)
    (ρ : Measure (E 6)) [IsFiniteMeasure ρ]
    (F : Set (E 6)) (hF : IsCompact F) (hsupp : ρ Fᶜ = 0)
    (C : ℝ) (hC : 0 < C)
    (hball : ∀ (x : E 6) (r : ℝ), 0 < r → r ≤ 1 →
      ρ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ (3.498 : ℝ))) :
    ∀ᵐ P ∂grassmannian 6 2 (Nat.le_add_left 2 4),
      ∃ f : E 6 → ℝ,
        (∀ y, 0 ≤ f y) ∧
        ρ.map (orthoProj P) = (areaOnPlane P).withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
        (∀ γ : ℝ≥0, 0 < (γ : ℝ) → (γ : ℝ) < 0.0003 →
          ∃ C_h : ℝ≥0, HolderWith C_h γ (fun y : P.1 ↦ f (y : E 6))) ∧
        (∀ y ∈ (P.1 : Set (E 6)), 0 < f y →
          ENNReal.ofReal 0.03 ≤ dimH (F ∩ orthoProj P ⁻¹' {y})) :=
  CodimTwo.Paper.theorem_1_3 hKM ρ F hF hsupp C hC hball

/-- Proposition 2.1 (`prop:matching`, conditional on `GWZShadingEstimate`). -/
theorem prop_2_1_matching {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4)
    {K : Set (Z k 2)} (fam : SingletonFamily k s K)
    (hGWZ : GWZShadingEstimate) :
    ∀ᵐ p ∂(@jointLaw k 2 fam.σ fam.hSFin),
      let J : EReal := lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2)
      let R : EReal :=
        lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
          massF fam.σ j p.1 p.2)
      ((2 * s : ℝ) : EReal) ≤ J ∧ min (J / 2) (4 : EReal) ≤ R :=
  SingletonRect.prop_2_1_matching hk hs3 hs4 fam hGWZ

/-- Proposition 3.1 (`prop:rect`, unconditional). -/
theorem prop_3_1_rectangle {s : ℝ} (hs3 : 3 < s) (hs4 : s < 4) {K : Set (Z 3 2)}
    (fam : SingletonFamily 3 s K) :
    ∀ᵐ p ∂(@jointLaw 3 2 fam.σ fam.hSFin),
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∃ i : ℕ, i ≤ j ∧
        ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ (1 + ε) * ((2 : ℝ)⁻¹ ^ i) ^ 2) <
          rectMass fam.σ p.1 p.2 ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ i) :=
  SingletonRect.prop_3_1_rectangle hs3 hs4 fam

/-- Lemma `flag` (unconditional dimension reduction). -/
theorem flag_reduction_lemma {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) {b : ℝ}
    (hb0 : 0 ≤ b) (hbj : b < j)
    (hbase : ∀ F : Set (E (j + m)), IsCompact F →
      ∀ᵐ U ∂grassmannian (j + m) j (Nat.le_add_right j m),
        dimH (singletonSection F U.1) ≤ ENNReal.ofReal b) :
    ∀ {k : ℕ} (hk : j ≤ k) (K : Set (E (k + m))), IsCompact K →
      ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m),
        dimH (singletonSection K V.1) ≤ ENNReal.ofReal b :=
  SingletonRect.flag_reduction_lemma hm hj hb0 hbj hbase

/-- Lemma `kakang:annulus` (Part V, conditional on `KakeyaMaximal3D`). -/
theorem lemma_kakang_annulus (hKM : KakeyaMaximal3D)
    {R b M_src C_ball M_test s : ℝ}
    (hR : 1 ≤ R) (hb : 0 < b) (hMs : 0 < M_src) (hCb : 0 < C_ball) (hMt : 0 < M_test)
    (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι]
        (ρi : ι → Measure (Z 4 2))
        (νi : ι → Kernel (Mat 4 2) (E 2))
        [∀ i, IsFiniteMeasure (ρi i)]
        [∀ i, IsSFiniteKernel (νi i)],
        (∀ i, ρi i (Metric.closedBall (0 : Z 4 2) R)ᶜ = 0) →
        (Measure.sum ρi) univ ≤ ENNReal.ofReal M_src →
        HasBallBound (Measure.sum ρi) s C_ball →
        (∀ A, A ∉ box 4 2 b → ∀ i, νi i A = 0) →
        (∀ A, (∑ i, νi i A univ) ≤ ENNReal.ofReal M_test) →
        ∀ j : ℕ, 1 ≤ j →
          let t : ℝ := (2 : ℝ)⁻¹ ^ j
          ∑ i, ∫⁻ A in box 4 2 b, ∫⁻ y : E 2,
              ENNReal.ofReal |annularField t (ρi i) A y| ∂(νi i A) ∂volume ≤
            ENNReal.ofReal (C * t ^ (0.0003 : ℝ)) :=
  CodimTwo.Kakeya.lemma_kakang_annulus hKM hR hb hMs hCb hMt hs_lo hs_hi

/-- Proposition `kakang:matching` (Part V, conditional on `KakeyaMaximal3D`). -/
theorem prop_kakang_matching (hKM : KakeyaMaximal3D)
    {s : ℝ} (hs_lo : 3.498 ≤ s) (hs_hi : s < 3.5)
    {K : Set (Z 4 2)} (fam : SingletonFamily 4 s K) :
    ∀ᵐ p ∂(@jointLaw 4 2 fam.σ fam.hSFin),
      let J : EReal := lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2)
      let R : EReal :=
        lowerDyadicExp (fun j ↦ massQ fam.σ j p.2 * massP fam.σ j p.1 p.2 /
          massF fam.σ j p.1 p.2)
      ((2 * s : ℝ) : EReal) ≤ J ∧ min (J / 2) (4 : EReal) ≤ R :=
  CodimTwo.Part5Four.prop_kakang_matching hKM hs_lo hs_hi fam

end CodimTwo.Registry
