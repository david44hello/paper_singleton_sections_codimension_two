-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import KPlaneVisibility.PermTransfer
public import KPlaneVisibility.Selection
public import KPlaneVisibility.HypPolar
public import KPlaneVisibility.LowPass
public import KPlaneVisibility.SourceAverage

/-!
# Shared definitions for the companion singleton-rectangle paper

Real-object definitions for *A rectangle estimate and angular concentration for singleton sections
in codimension two*:
- Dyadic output cells, joint law `dΓ = dA dσ_A(x)`, spatial average `μ = ∫ σ_A dA`, output
  pushforward `ν_A = (P_A)_# σ_A`, dyadic cell masses `q_t, p_t, f_t`, and lower dyadic local
  exponents `liminf_{t ↓ 0} log_t(·)` (Proposition 2.1).
- Rectangle mass `F_{r,R}(A, x) = σ_A {x' = (y', z') : ‖y' - y‖ ≤ R ∧ ‖P_A(x' - x)‖ ≤ r}`
  (Proposition 3.1).
- Verbatim Guth–Wang–Zahl Theorem 1.1 (3D Kakeya set estimate for dense tube shadings,
  arXiv:2601.14411v1, pp. 1–2) stated as a typed `Prop` (`GWZShadingEstimate`), with zero custom
  axioms.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace SingletonRect

open KPlane

/-! ### Dyadic output cubes and mass functions (Section 2) -/

/-- The index of the half-open dyadic cube of side `2⁻ʲ` containing `w ∈ ℝᵐ`. -/
def outputCell {m : ℕ} (j : ℕ) (w : E m) : Fin m → ℤ :=
  fun i ↦ ⌊(2 : ℝ) ^ j * w i⌋

/-- The half-open dyadic cube in `ℝᵐ` with index `q` at level `j`. -/
def outputCube {m : ℕ} (j : ℕ) (q : Fin m → ℤ) : Set (E m) :=
  {w | outputCell j w = q}

/-- The spatial average measure `μ = ∫ σ_A dA` on `ℝᵏ × ℝᵐ` for a kernel `σ` on matrices. -/
def spatialAvg {k m : ℕ} (σ : Kernel (Mat k m) (Z k m)) : Measure (Z k m) :=
  (volume : Measure (Mat k m)).bind (fun A ↦ σ A)

/-- The output pushforward measure `ν_A = (P_A)_# σ_A` on `ℝᵐ`. -/
def outputPush {k m : ℕ} (σ : Kernel (Mat k m) (Z k m)) (A : Mat k m) : Measure (E m) :=
  (σ A).map (PA A)

/-- The joint law `dΓ = dA dσ_A(x)` on `Mat k m × Z k m`. -/
def jointLaw {k m : ℕ} (σ : Kernel (Mat k m) (Z k m)) [IsSFiniteKernel σ] :
    Measure (Mat k m × Z k m) :=
  (volume : Measure (Mat k m)).compProd σ

/-- The dyadic spatial-average cell mass `q_{2⁻ʲ}(x) = μ(Q_{2⁻ʲ}(x))`. -/
def massQ {k m : ℕ} (σ : Kernel (Mat k m) (Z k m)) (j : ℕ) (x : Z k m) : ℝ :=
  (spatialAvg σ (cube j (cell j x))).toReal

/-- The dyadic output cell mass `p_{2⁻ʲ}(A, x) = ν_A(Q_{2⁻ʲ}(P_A x))`. -/
def massP {k m : ℕ} (σ : Kernel (Mat k m) (Z k m)) (j : ℕ) (A : Mat k m) (x : Z k m) : ℝ :=
  (outputPush σ A (outputCube j (outputCell j (PA A x)))).toReal

/-- The dyadic individual spatial cell mass `f_{2⁻ʲ}(A, x) = σ_A(Q_{2⁻ʲ}(x))`. -/
def massF {k m : ℕ} (σ : Kernel (Mat k m) (Z k m)) (j : ℕ) (A : Mat k m) (x : Z k m) : ℝ :=
  (σ A (cube j (cell j x))).toReal

/-- Base-`2⁻ʲ` logarithm of a nonnegative quantity `v` at dyadic scale `t = 2⁻ʲ` (`j ≥ 1`):
`log_{2⁻ʲ}(v) = -log(v) / (j log 2)` for `v > 0`, and `+∞` for `v ≤ 0`. -/
def dyadicLog (j : ℕ) (v : ℝ) : EReal :=
  if v ≤ 0 then ⊤
  else ((-Real.log v / ((j : ℝ) * Real.log 2) : ℝ) : EReal)

/-- Lower dyadic local exponent `liminf_{j → ∞} log_{2⁻ʲ}(v j)`. -/
def lowerDyadicExp (v : ℕ → ℝ) : EReal :=
  Filter.liminf (fun j : ℕ ↦ dyadicLog j (v j)) Filter.atTop

/-! ### Rectangle mass in five dimensions (Section 3) -/

/-- The `(r, R)`-rectangle about `x = (y, z)` in `(y, P_A x)` coordinates:
`{x' = (y', z') : ‖y' - y‖ ≤ R ∧ ‖P_A(x' - x)‖ ≤ r}`. -/
def rectSet {k m : ℕ} (A : Mat k m) (x : Z k m) (r R : ℝ) : Set (Z k m) :=
  {x' | ‖x'.1 - x.1‖ ≤ R ∧ ‖PA A (x' - x)‖ ≤ r}

/-- The individual rectangle mass `F_{r,R}(A, x) = σ_A(rectSet A x r R)`. -/
def rectMass {k m : ℕ} (σ : Kernel (Mat k m) (Z k m)) (A : Mat k m) (x : Z k m) (r R : ℝ) :
    ℝ≥0∞ :=
  σ A (rectSet A x r R)

/-! ### Verbatim Guth–Wang–Zahl Theorem 1.1 (arXiv:2601.14411v1, pp. 1–2) -/

/-- A `δ`-tube in `ℝ³`: the `δ`-neighborhood of a unit line segment `{p + t • v : t ∈ [0, 1]}`
with `‖v‖ = 1`. -/
def IsDeltaTube (δ : ℝ) (T : Set (E 3)) : Prop :=
  ∃ (p v : E 3), ‖v‖ = 1 ∧ T = Metric.thickening δ ((fun t : ℝ ↦ p + t • v) '' Set.Icc (0 : ℝ) 1)

/-- A shading `Y` of a finite tube family `𝒯`: each `Y T` is a measurable subset of `T`. -/
def IsTubeShading (𝒯 : Finset (Set (E 3))) (Y : Set (E 3) → Set (E 3)) : Prop :=
  ∀ T ∈ 𝒯, MeasurableSet (Y T) ∧ Y T ⊆ T

/-- The shaded union `U(𝒯, Y) = ⋃_{T ∈ 𝒯} Y(T)`. -/
def shadedUnion (𝒯 : Finset (Set (E 3))) (Y : Set (E 3) → Set (E 3)) : Set (E 3) :=
  ⋃ T ∈ 𝒯, Y T

/-- The convex clustering density `Δ(𝒯, K) = (∑_{T ∈ 𝒯, T ⊆ K} |T|) / |K|` (Guth–Wang–Zahl (2)). -/
def convexDensity (𝒯 : Finset (Set (E 3))) (K : Set (E 3)) : ℝ :=
  open Classical in
  (∑ T ∈ 𝒯.filter (fun T ↦ T ⊆ K), (volume T).toReal) / (volume K).toReal

/-- Upper bound `Δ_max(𝒯) ≤ M` on convex clustering density over all convex sets `K ⊆ ℝ³` of
positive finite volume (Guth–Wang–Zahl (3)). -/
def ConvexMaxDensityLe (𝒯 : Finset (Set (E 3))) (M : ℝ) : Prop :=
  ∀ K : Set (E 3), Convex ℝ K → 0 < (volume K).toReal → convexDensity 𝒯 K ≤ M

/-- Lower bound `λ(𝒯, Y) ≥ lam` on the average shading density
`(∑_{T ∈ 𝒯} |Y(T)|) / (∑_{T ∈ 𝒯} |T|)` (Guth–Wang–Zahl (5)). -/
def ShadingDensityGe (𝒯 : Finset (Set (E 3))) (Y : Set (E 3) → Set (E 3)) (lam : ℝ) : Prop :=
  lam * (∑ T ∈ 𝒯, (volume T).toReal) ≤ ∑ T ∈ 𝒯, (volume (Y T)).toReal

/-- **Guth–Wang–Zahl Theorem 1.1** (arXiv:2601.14411v1, p. 2, eq. (6)):
For every `β > 0`, there exist `η > 0` and `δ₀ > 0` such that for all `0 < δ ≤ δ₀`,
every finite set `𝒯` of `δ`-tubes in `ℝ³` with `Δ_max(𝒯) ≤ δ^(-η)` and every shading `Y` of `𝒯`
with `λ(𝒯, Y) ≥ δ^η` satisfies `|U(𝒯, Y)| ≥ δ^β ∑_{T ∈ 𝒯} |T|`. -/
def GWZShadingEstimate : Prop :=
  ∀ β : ℝ, 0 < β → ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (𝒯 : Finset (Set (E 3))) (Y : Set (E 3) → Set (E 3)),
        (∀ T ∈ 𝒯, IsDeltaTube δ T) →
        ConvexMaxDensityLe 𝒯 (δ ^ (-η)) →
        IsTubeShading 𝒯 Y →
        ShadingDensityGe 𝒯 Y (δ ^ η) →
        δ ^ β * (∑ T ∈ 𝒯, (volume T).toReal) ≤ (volume (shadedUnion 𝒯 Y)).toReal

/-- The standard regularity hypotheses on a measurable family of Frostman measures supported on
singleton sections in a bounded matrix chart (`Proposition 2.1` and `Proposition 3.1`). -/
structure SingletonFamily (k : ℕ) (s : ℝ) (K : Set (Z k 2)) where
  /-- Matrix-chart bound `b > 0` (`A ∈ box k 2 b`). -/
  b : ℝ
  hb : 0 < b
  /-- Uniform upper bound `Cmass > 0` on total masses `σ_A(ℝⁿ)`. -/
  Cmass : ℝ
  hCmass : 0 < Cmass
  /-- Uniform Frostman ball constant `Cfrost > 0`. -/
  Cfrost : ℝ
  hCfrost : 0 < Cfrost
  /-- Compact support set `K ⊆ ℝ^{k+2}`. -/
  hK : IsCompact K
  /-- Measurable family `σ_A` of finite Borel measures on `K`. -/
  σ : Kernel (Mat k 2) (Z k 2)
  hSFin : IsSFiniteKernel σ
  hsupp : ∀ A, σ A Kᶜ = 0
  hmass : ∀ A, σ A univ ≤ ENNReal.ofReal Cmass
  hzero : ∀ A, A ∉ box k 2 b → σ A = 0
  hfrost : ∀ A x r, 0 < r → r ≤ 1 →
    σ A (Metric.closedBall x r) ≤ ENNReal.ofReal (Cfrost * r ^ s)
  hsing : ∀ᵐ p ∂(@jointLaw k 2 σ hSFin), p.2 ∈ sing p.1 K

end SingletonRect
