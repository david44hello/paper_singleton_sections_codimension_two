<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

This partial release formalizes **Theorem 1.3** (`thm:uniform`, unconditional), **Theorem 1.4** (`kak:density`, conditional on the explicit hypothesis `KakeyaMaximal3D`), **Proposition 31.1** (`refine:matching`, conditional on the explicit hypothesis `GWZShadingEstimate`), **Proposition 32.1** (`refine:rectangle`, unconditional), **Lemma 7.1** (`flag`, unconditional), the fixed-symbol (`psiDyadic`) case of **Lemma 24.1** (`kakang:annulus`, conditional on `KakeyaMaximal3D`), and **Proposition 24.2** (`kakang:matching`, conditional on `KakeyaMaximal3D`). **Theorems 1.2, 1.5, 1.6, and 27.1 are omitted and not proved in this repository.** The cited inputs `KakeyaMaximal3D` and `GWZShadingEstimate` are passed as explicit theorem hypotheses and are not proved in this repository (no custom kernel axioms). Comparator checks that `RegistrySolution.lean` proves the exact Lean declarations stated in `RegistryChallenge.lean`; it does not check them against the paper.

| Check | What it tells the reader | Result |
| :--- | :--- | :--- |
| Lean 4 | all 7 proofs type-check in Lean 4's kernel with no custom kernel axioms (3 unconditional; 4 conditional on explicit cited hypotheses) | passed |
| nanoda | an independent proof checker (`nanoda 0.4.32`) type-checks the exported proof environment | passed |
| Comparator | the 7 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed (7 of 7) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_singleton_sections_codimension_two/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 3 of the paper.

(In version 3, Conjecture 1.1 precedes Theorem 1.2.)

# Lean 4 Formalization — Singleton Sections in Codimension Two (Partial Release)

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a plain-English reading guide and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the mapping of selected paper results (with separate rows for the two cases of Theorem 1.2) to Lean declarations.

## What is proved and what is omitted

- **Proved (unconditional; standard kernel axioms only):**
  - **Theorem 1.3** (`thm:uniform`): `CodimTwo.Paper.theorem_1_2`
  - **Proposition 32.1** (`refine:rectangle`): `SingletonRect.prop_3_1_rectangle`
  - **Lemma 7.1** (`flag`): `SingletonRect.flag_reduction_lemma`
- **Proved (conditional on explicit theorem hypotheses, not proved in this repository; standard kernel axioms only):**
  - **Theorem 1.4** (`kak:density`, for finite measures of compact support with ball exponent `3.498`, for almost every plane, and for fibers where the density is positive): `CodimTwo.Paper.theorem_1_3` (hypothesis `KakeyaMaximal3D`)
  - **Lemma 24.1** (`kakang:annulus`, for the fixed dyadic annular symbol `psiDyadic`): `CodimTwo.Kakeya.lemma_kakang_annulus` (hypothesis `KakeyaMaximal3D`)
  - **Proposition 24.2** (`kakang:matching`): `CodimTwo.Part5Four.prop_kakang_matching` (hypothesis `KakeyaMaximal3D`)
  - **Proposition 31.1** (`refine:matching`): `SingletonRect.prop_2_1_matching` (hypothesis `GWZShadingEstimate`)
- **Omitted from this release:** **Theorem 1.2** (`thm:main`), **Theorem 1.5** (`lead:main`), **Theorem 1.6** (`second:main`), and **Theorem 27.1** (`scale:three`, Part VI) are not formalized in this repository.

## What is assumed

Two external results from the literature are stated as named `Prop` definitions and passed as explicit hypotheses to the theorems that use them (neither is proved in this repository and neither is declared as a custom axiom):

1. `CodimTwo.KakeyaMaximal3D` (in `CodimTwo/Defs.lean`): the 3D Kakeya maximal estimate at exponent 3, passed explicitly to Theorem 1.4, the fixed-symbol (`psiDyadic`) case of Lemma 24.1, and Proposition 24.2.
2. `SingletonRect.GWZShadingEstimate` (in `SingletonRect/Defs.lean`): the 3D Kakeya shading estimate of Guth–Wang–Zahl, passed explicitly to Proposition 31.1.

## How to verify

From inside `lean/`:

```bash
bash scripts/check.sh
```

This checks the frozen statement checksums (`FROZEN_STATEMENTS_SHA256SUMS`), scans all Lean sources for forbidden constructs, builds the Lean library (`lake --no-cache build`), and audits every declaration in `CLAIM_MAP.tsv` to confirm it uses only Lean's three standard kernel axioms. Four of the seven proved declarations assume an explicit cited external hypothesis as listed above.

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE) and [THIRD_PARTY.md](THIRD_PARTY.md).
