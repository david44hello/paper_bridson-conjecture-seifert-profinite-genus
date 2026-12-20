# Kernel axiom audit

Lean reported dependencies for 32 distinct declarations in 32 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BridsonSeifertProfinite.boundary_cone_cyclicity_and_sign_norm` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.cor_bridson_fp2_rigidity` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.cor_bridson_square_embedding` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.cor_bridson_square_genus_countable_infinite` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.cor_fuchsian_recovery` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.cor_prescribed` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.cyclic_kernel_sign_fg_and_z_iso` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.cyclotomic_prescribed_genus_core` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.interfaces_nonvacuous` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.kernel_density_betti_gap_and_relators` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.lattice_cocycle_coboundary` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.lem_compare_towers` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.lem_cyclic_kernel` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.lem_pro_two_detection` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.luck_eigenvalue_cutoff_limit` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.nonorientable_example_arithmetic_and_no_surj_int` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.pro_two_top_count_asymptotic` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.products_algebraic_cores` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.prop_nonorientable_example` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.public_abstract_stallings_embedding` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.seifert_common_unit_zero_euler_integrality` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.seifert_residue_scaling_and_nonorientable_halving` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.sl_pow_two_center_trivial_and_frob_surj` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.thm_boundary` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.thm_closed_genus_hyperbolic_zero_euler` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.thm_closed_genus_rigid` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.thm_kernel_density` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.thm_products_embedding` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.thm_products_fp2_onto` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.thm_products_prescribed_iso` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.thm_stallings` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.torsion_free_seifert_extension_constraints` | 27 | `propext` |
