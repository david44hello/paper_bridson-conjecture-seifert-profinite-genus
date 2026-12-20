# Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bridson-conjecture-seifert-profinite-genus).

This folder formalizes Theorems 2.1, 3.1, 3.3, 4.1, and 5.1, Proposition 4.3, Lemmas 2.2, 2.3, and 4.2, Corollaries 2.4, 3.2, and 4.4, and the public-abstract finitely generated residually finite embedding reading of Theorem 3.3, together with unconditional Mathlib proofs of the core characteristic-two `SL_{2^k}` scalar-matrix and Frobenius squaring lemmas, representation-count asymptotics (given the count split, bounds, and `SL_n` size estimate), the Lück eigenvalue spectral-cutoff limit (using Weierstrass approximation), Betti-gap arithmetic, countable subgroup and finite-index coset saturation and subdirect pair-surjectivity lemmas, sign-action finite generation, crystallographic cocycle averaging, torsion-free Seifert extension constraints, Seifert residue scaling and nonorientable orientation-double-cover halving, zero-Euler common-unit integrality, concrete nonorientable `ℝP²` arithmetic with finite abelianization and vanishing `Hom(G, ℤ)`, the cyclotomic prime and exact index-`m` genus construction, and boundary abelianity, Klein-bottle isomorphism, and sign-vector Nielsen normalization. The formalization uses Lean's three standard axioms with no custom axioms; external profinite, geometric, and individual recognition inputs enter explicitly as named structure hypotheses.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof guide, scope of each claim, external inputs, and verification record.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain`) and run from the `lean/` directory:

```bash
bash scripts/check.sh
```

The command exits 0 and ends with:

```text
Audited 32 distinct declarations across 32 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
