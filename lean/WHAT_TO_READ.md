# What to Read

Theorem numbers as in version 3 of the paper (where Conjecture 1.1 precedes Theorem 1.2).

This folder holds a partial Lean 4 formalization of selected results from *In Codimension Two, the Singleton Section Set of Every Compact Set Has Dimension at Most 3.49 for Almost Every k-Plane, However Large k Is* (version 3).

## Start here

1. **[RegistryChallenge.lean](RegistryChallenge.lean)** — The seven formal statements checked by this package; it directly imports only the four listed core definition files (`CodimTwo/Defs.lean`, `CodimTwo/Kakeya/Defs.lean`, `SingletonRect/Defs.lean`, `KPlaneVisibility/Defs.lean`).
2. **[CLAIM_MAP.tsv](CLAIM_MAP.tsv)** — Mapping of selected paper results (with separate rows for the two cases of Theorem 1.2), showing which results are proved in this package and which results (Theorems 1.2, 1.5, 1.6, and 27.1) are omitted.
3. **[CodimTwo/Defs.lean](CodimTwo/Defs.lean)** and **[SingletonRect/Defs.lean](SingletonRect/Defs.lean)** — Core geometric definitions (`areaOnPlane`, `orthoProj`, `SingletonFamily`, `rectMass`) and the two external cited hypotheses (`KakeyaMaximal3D`, `GWZShadingEstimate`). Neither external hypothesis is proved in this repository; each is passed as an explicit theorem hypothesis.

## Main proved modules

- **Theorem 1.3 (`thm:uniform`):** `CodimTwo/Theorem12Uniform.lean` (unconditional).
- **Theorem 1.4 (`kak:density`) and Part V Kakeya density pipeline:**
  - `CodimTwo/Kakeya/FourVolume.lean` — 6D 4-volume inverse `0.994`-moment bound, uniformly truncated at `r₀⁴` (`r₀ > 0`), for measures of bounded support and ball exponent `3.498 ≤ s < 3.5`.
  - `CodimTwo/Kakeya/CenteredSlab.lean` — Centered scalar slab (`-3.98`) and angular union (`-2.77`) tail bounds for `3.498 ≤ s < 3.5`, using the preceding inverse-moment bound (`HasInverseMoment0994`).
  - `CodimTwo/Kakeya/TransverseSource.lean`, `TotalSourceTrace.lean`, `KeepingBin.lean`, `TransverseSourceCombine.lean`, `TwoAngleSwitch.lean` — Dyadic transverse-band source estimate (for `3.498 ≤ s < 3.5` and bounded Frostman data) and two-angle switch (for separated directions).
  - `CodimTwo/Kakeya/CenteredScalar.lean` — Weak integrated-test and positive disk-count bounds (see `AnnulusGain.lean` for the height estimates).
  - `CodimTwo/Kakeya/AnnulusGain.lean` — Height estimates and the fixed-symbol (`psiDyadic`) case of **Lemma 24.1** (`kakang:annulus`, conditional on `KakeyaMaximal3D`).
  - `CodimTwo/Kakeya/DensityHolder.lean` — **Theorem 1.4** (`kak:density`, conditional on `KakeyaMaximal3D`, for finite measures of compact support with ball exponent `3.498`, for almost every plane, and for fibers where the density is positive).
  - `CodimTwo/Part5Four/KakangMatching.lean` — **Proposition 24.2** (`kakang:matching`, conditional on `KakeyaMaximal3D`).
- **Flag reduction and singleton-rectangle foundation:**
  - `SingletonRect/FlagReduction.lean` — **Lemma 7.1** (`flag`, unconditional).
  - `SingletonRect/Prop21Matching.lean` — **Proposition 31.1** (`refine:matching`, conditional on `GWZShadingEstimate`).
  - `SingletonRect/Prop31Rectangle.lean` — **Proposition 32.1** (`refine:rectangle`, unconditional).

## Checking the build

Run `bash scripts/check.sh` inside `lean/`. Comparator checks that `RegistrySolution.lean` proves the exact Lean declarations stated in `RegistryChallenge.lean`; it does not check them against the paper. Only Lean's three standard kernel axioms are used; four of the seven proved declarations assume an explicit cited external hypothesis (`KakeyaMaximal3D` or `GWZShadingEstimate`).
