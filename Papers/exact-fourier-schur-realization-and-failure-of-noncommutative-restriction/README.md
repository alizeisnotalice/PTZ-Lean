# Exact Fourier–Schur realization and failure of noncommutative restriction — Verified Lean 4 formalization

This source-only package formalizes the numbered theorem proof chains in Version 6, using actual finite-rank group Fourier witnesses, actual semidirect-product regular representation, actual Haar graph, actual trace norm and all matrix amplification levels. In particular, no GPPW or Fourier-to-Schur theorem is inserted as a hypothesis: the needed fixed-i separation and actual localization proof are formalized. Mathematical attribution stays with the paper and its cited antecedents.

Pinned Lean 4 v4.20.0 and mathlib c211948581bde9846a99e32d97a03f0d5307c31e, including pinned inherited dependencies in lake-manifest.json. No generated .olean files are distributed. The root target imports the actual Paper module; the source closure has 184 project modules. All Lean source files match the independently rebuilt package. A clean source-only build of the 183-module core completed successfully (6968 jobs), followed by a separate clean compilation of the integrated-diagonal trace supplement and a build of the final 184-module umbrella (6969 jobs). All 199 main and 5 supplemental direct axiom audits returned exactly propext, Classical.choice, Quot.sound.

Replay:
```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build R407
lake env lean AuditMain.lean
lake env lean AuditTraceIntegral.lean
```

If cache fetch is unavailable, `lake build R407` compiles the dependencies from their pinned sources. Do not run lake update to change pins. AuditMain and AuditTraceIntegral print transitive axioms of the original paper declarations and major proof dependencies. Only Lean's standard propext, Classical.choice, and Quot.sound are permitted. STATEMENT-MAP.md describes the precise encoding and scope. Independently compare the manuscript SHA and theorem statements; successful typechecking is not a substitute for this semantic correspondence.

Published manuscript: [Hexagon 2612.07739v1](https://hexagonmath.org/2612.07739v1). See STATEMENT-MAP.md for each of the five original numbered statements and scope; the fixed-i specialization of GPPW required by Corollary 1.2 is itself proved. The build logs are independently reproduced with local paths normalized.
