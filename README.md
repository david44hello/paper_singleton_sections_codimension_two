# In Codimension Two, the Singleton Section Set of Every Compact Set Has Dimension at Most $3.49$ for Almost Every $k$-Plane, However Large $k$ Is

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/NLRQN.WPRTP  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25748863  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25731253

## Abstract

For a compact set $K\subset\mathbb{R}^n$ and a $k$-dimensional linear subspace $V$, let $`S_V(K)`$ be the set of points $x\in K$ for which the affine plane $x+V$ meets $K$ only at $x$. Yuming He, in private correspondence, conjectured that, for $2\le k<n$, the Hausdorff dimension of $`S_V(K)`$ is at most $n-k+1$ for almost every $V$. We study codimension two, $n=k+2$, where the conjectured bound is $3$ and the general bound $n-k/2=2+k/2$ grows with $k$. For every compact set $K\subset\mathbb{R}^{k+2}$ and almost every $V$, we prove that the dimension of $`S_V(K)`$ is at most $3.367$ if $k=3$ and at most $3.49$ for every $k\ge4$. In every fixed codimension $m\ge2$ we also obtain a bound strictly below $2m$ that does not depend on $k$. The bounds $3.367$ and $3.49$ use the Kakeya set estimate in three dimensions, in the form of a 2026 preprint by Guth, Wang, and Zahl; without a three-dimensional Kakeya estimate, our argument gives $3.37$ and $7/2$. With the Kakeya maximal estimate in three dimensions, which was proved in a 2026 preprint by OpenAI, we prove that, if a compactly supported measure on $\mathbb{R}^6$ gives mass at most $Cr^{3.498}$ to every ball of radius $r\le1$, then almost every orthogonal projection of it to a plane has a Hölder continuous density. In general, the conjectured bound $3$ remains open.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_singleton_sections_codimension_two/tree/main/lean

This partial Lean 4 formalization covers 7 selected results of version 3 of the paper (where Conjecture 1.1 precedes Theorem 1.2) using only Lean's three standard axioms and no custom axioms: **Theorem 1.3** (`thm:uniform`, unconditional), **Proposition 32.1** (`refine:rectangle`, unconditional), **Lemma 7.1** (`flag`, unconditional), **Theorem 1.4** (`kak:density`, given the explicit cited hypothesis `KakeyaMaximal3D`, which is not proved in this repository), the fixed-symbol (`psiDyadic`) case of **Lemma 24.1** (`kakang:annulus`, given `KakeyaMaximal3D`), **Proposition 24.2** (`kakang:matching`, given `KakeyaMaximal3D`), and **Proposition 31.1** (`refine:matching`, given the explicit cited hypothesis `GWZShadingEstimate`, which is not proved in this repository). **Theorems 1.2, 1.5, 1.6, and 27.1 are omitted and are not formalized in this repository.** All 7 compared theorems pass `lake comparator` statement matching against `lean/RegistryChallenge.lean` and independent proof checking with `nanoda`. Comparator checks that `RegistrySolution.lean` proves the exact Lean declarations stated in `RegistryChallenge.lean`; it does not check them against the paper. See `lean/README.md`, `lean/WHAT_TO_READ.md`, and `lean/CLAIM_MAP.tsv` for details and local verification commands.

## Contents

- `paper/singleton_sections_codimension_two_v3.pdf`: the paper (v3, 147 pages).
- `paper/singleton_sections_codimension_two_v3.tex`: its LaTeX source.
- `lean/`: partial Lean 4 verification files (`lean/README.md`, `lean/WHAT_TO_READ.md`, `lean/CLAIM_MAP.tsv`).
- `LICENSE`: license terms.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE`. Third-party files in `lean/third_party/` keep their original licenses as noted in `lean/THIRD_PARTY.md`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_singleton_sections_codimension_two/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_singleton_sections_codimension_two/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 22:34:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982074** (`2026-12-28 22:59:35 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_singleton_sections_codimension_two/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_singleton_sections_codimension_two/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 01:21:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982091** (`2026-12-29 02:40:39 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_singleton_sections_codimension_two/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_singleton_sections_codimension_two/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 10:32:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982148** (`2026-12-29 10:35:48 UTC`)
- **`lean_v3`** — [`timestamps/lean_v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_singleton_sections_codimension_two/blob/main/timestamps/lean_v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_singleton_sections_codimension_two/blob/main/timestamps/lean_v3/SHA256SUMS.txt) (184 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 21:32:51 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 21:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
