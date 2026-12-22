# Kernel axiom audit

Lean reported dependencies for 19 distinct declarations in 19 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BridsonSeifertProfinite.group_fg_of_augmentation_ideal_fg` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.isGrothendieckHom_iff_profiniteCompletion_isIso` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_abstract_stallings_embedding` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_cor_2_4_fuchsian_recovery` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_cor_3_2a_bridson_conjecture` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_cor_3_2bc_square_genus` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_cor_4_4_prescribed` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_lem_2_2_pro_two_detection` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_lem_2_3_compare_towers` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_lem_4_2_cyclic_kernel` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_prop_4_3_nonorientable_example` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_thm_2_1_kernel_density` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_thm_3_1_products` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_thm_3_3_stallings` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_thm_4_1a_rigid` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_thm_4_1b_genus` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.paper_thm_5_1_boundary` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.prop_nonorientable_example_unconditional` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BridsonSeifertProfinite.stallings_bieri_factor_surj` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
