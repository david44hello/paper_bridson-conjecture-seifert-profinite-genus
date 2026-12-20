# Bridson's Conjecture Proven, Settling When Finite Quotients Identify Seifert 3-Manifold Groups

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 20, 2026 UTC; mathematics unchanged since `v1`; Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25448740](https://doi.org/10.5281/zenodo.25448740) · [Zenodo (`v1`): 10.5281/zenodo.25439878](https://doi.org/10.5281/zenodo.25439878) · [Latest version (Zenodo): 10.5281/zenodo.25439877](https://doi.org/10.5281/zenodo.25439877)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_bridson-conjecture-seifert-profinite-genus/tree/v2) · [`v1`](https://github.com/david44hello/paper_bridson-conjecture-seifert-profinite-genus/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/WHAT_TO_READ.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_bridson-conjecture-seifert-profinite-genus/tree/main/timestamps)

[Read the v2 paper](paper/bridson_conjecture_seifert_profinite_genus_v2.pdf) · [v2 LaTeX source](paper/bridson_conjecture_seifert_profinite_genus_v2.tex)

## Summary

We prove that every continuous epimorphism from the profinite completion of a finitely generated group onto the profinite completion of a non-elementary finitely generated Fuchsian group with topologically finitely generated kernel comes from a discrete epimorphism up to an automorphism of the target completion, and the discrete kernel is dense in the profinite kernel. As applications, we prove Bridson's conjecture on finite direct products of free groups and resolve the embedding question of Bridson, Reid and Spitler: every finitely generated residually finite group with the same finite quotients as a finite product of non-elementary finitely generated Fuchsian groups and a finitely generated free abelian group embeds in that product inducing an isomorphism of profinite completions, and under rational FP₂ the embedding is onto (and likewise for a family of subdirect products including the Stallings–Bieri groups). We also classify all finitely generated residually finite groups with the same finite quotients as the fundamental group of any compact orientable Seifert three-manifold. For nonempty boundary the group is determined uniquely; for closed manifolds, ambiguity occurs only when the base is hyperbolic and the Euler number vanishes, governed by a single common unit acting on the exceptional fibre residues. Over nonorientable bases this yields nonisomorphic pairs with finite abelianization that do not fibre over the circle, correcting the periodic surface-bundle description of Wilkes, and realizes every positive integer as the size of the absolute profinite genus of a Seifert rational homology three-sphere. To the extent permitted by Mathlib, these results are verified in Lean.

## Contents

- `paper/bridson_conjecture_seifert_profinite_genus_v2.pdf` — Version v2 preprint (13 pages, US Letter)
- `paper/bridson_conjecture_seifert_profinite_genus_v2.tex` — Standalone LaTeX source (`amsart`) for version v2
- `lean/` — Lean 4.35.0 formalization, claim map, audit scripts, and [verification guide](lean/WHAT_TO_READ.md)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/bridson_conjecture_seifert_profinite_genus_v2.pdf` and `paper/bridson_conjecture_seifert_profinite_genus_v2.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 05:35:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980885** (`2026-12-20 05:50:32 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (30 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:05:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
