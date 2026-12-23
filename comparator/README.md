# Comparator Challenge

This folder holds the separate statement file (`Challenge.lean`) and configuration (`comparator.json`) for checking all **19 declarations** in `../lean/` — the **15 main theorems** covering all 12 numbered results of the paper plus the abstract subdirect embedding (`BridsonSeifertProfinite/Paper/MainTheorems.lean`) and the **4 standalone declarations proved with no outside input** (`BridsonSeifertProfinite/Paper/Statements.lean`) — with `lake comparator`.

## Verification Modes

From a workspace exposing both `BridsonSeifertProfinite` and `Challenge` (using `comparator/lakefile.toml` and `comparator/comparator.json`, with `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`):

- **Standard mode:** `lake comparator --config=comparator.json` (Lean default kernel and bundled `nanoda`).
- **Paranoid mode:** `lake comparator --paranoid --config=comparator.json` (Lean default kernel, `leanchecker-paranoid --silent --from-export`, `lean4lean`, bundled `nanoda`, `con-leche`, and `con-ron`).
- **Standalone `nanoda 0.4.32` mode:** configure `"external_kernels": { "nanoda": ["<path-to-nanoda-0.4.32>"] }` with `enable_nanoda` omitted or `false`, and run `lake comparator --config=<config>`.

The bundled `nanoda` is in the `bin` folder of the Lean toolchain. That folder must be on `PATH`: `export PATH="$(lean --print-prefix)/bin:$PATH"`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
