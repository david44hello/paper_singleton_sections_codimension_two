-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CodimTwo.Defs
public import CodimTwo.Theorem12Uniform
public import CodimTwo.Kakeya.DensityHolder

/-!
# Statements of the Proved Main Theorems of this paper (Version 3 — Partial Scope)

Collects the two Section 1 Main Theorems proved in this partial release of
*In Codimension Two, the Singleton Section Set of Every Compact Set Has Dimension at Most 3.49
for Almost Every k-Plane, However Large k Is* (version 3):

- **Theorem 1.2 (`thm:uniform`):** `theorem_1_2` (`2m - ε_m` for all `m ≥ 2`, `k ≥ 1`,
  unconditional, Kakeya-free).
- **Theorem 1.3 (`kak:density`):** `theorem_1_3` (Hölder-continuous planar projection density of
  every order `0 < γ < 0.0003` and positive-fiber dimension `≥ 0.03` in `ℝ⁶`), given
  `KakeyaMaximal3D`.

Theorems 1.1, 1.4, 1.5, and Part VI Theorem `scale:three` are omitted from this partial release.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CodimTwo.Paper

open KPlane SingletonRect CodimTwo

/-- **Theorem 1.2 (`thm:uniform`).**
For each integer `m ≥ 2` there exists `ε_m > 0`, depending only on `m`, such that for every
`k ≥ 1` and every compact `K ⊆ ℝ^{k+m}`, `dim_H S_V(K) ≤ 2m - ε_m` for almost every
`V ∈ G(k+m, k)`. Unconditional and Kakeya-free. -/
theorem theorem_1_2 {m : ℕ} (hm : 2 ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k : ℕ} (_hk : 1 ≤ k) (K : Set (E (k + m))), IsCompact K →
      ∀ᵐ V ∂grassmannian (k + m) k (Nat.le_add_right k m),
        dimH (singletonSection K V.1) ≤ ENNReal.ofReal (2 * (m : ℝ) - ε) :=
  CodimTwo.theorem_1_2 hm

/-- **Theorem 1.3 (`kak:density`).**
Let `ρ` be a finite positive measure on `ℝ⁶` supported on a compact set `F ⊆ ℝ⁶` (`ρ Fᶜ = 0`)
such that `ρ(B(x, r)) ≤ C r^{3.498}` for all `x ∈ ℝ⁶` and `0 < r ≤ 1`. Given `KakeyaMaximal3D`,
for almost every 2-plane `E ∈ G(6, 2)`, the projected measure `(Π_E)_# ρ` has a nonnegative
density `f_E` with respect to 2D area on `E` that is Hölder continuous of every order
`0 < γ < 0.0003`, and for every `y ∈ E` with `f_E(y) > 0`, `dim_H (F ∩ Π_E⁻¹(y)) ≥ 0.03`. -/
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
  CodimTwo.Kakeya.theorem_1_3_proved hKM ρ F hF hsupp C hC hball

end CodimTwo.Paper
