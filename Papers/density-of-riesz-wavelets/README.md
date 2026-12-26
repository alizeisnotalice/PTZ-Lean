# Density of Riesz Wavelets — R157 full actual public v2
Public manuscript 2612.07145v2, main.tex SHA f3e4a0c17bd07376702703e71e337dcc966a2f5d9ff28ec7d3d916f31c5eb931. Lean v4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
191 recursive source modules. All ten numbered source statements, with actual Fourier L²/physical affine bases, true geometric tilings and spectra, real-valued and weighted forms, exact coefficient norm, positive details, full general Hardy matrix criterion with separately proved uniform scalar H² Corona receiver, exact square Riesz bounds, closure, ordinary and Parseval completion and scalar distance. See SOURCE-CROSSWALK.md for literal statement map and exact quantifiers.
Independent source-only cold replay completed 191/191 modules and 28/28 direct standard-only audits on 2026-12-26, preserving the exact pinned third-party dependency cache but rebuilding all project objects. No author-built proof objects were accepted. See audit/cold-axioms.log, audit/fresh-module-hashes.json and audit/cold-replay.log. This is Lean verification, not Palomar registration or peer review.
Replay:
    lake build R157.AllPublicV2Audit
    lake env lean R157/AllPublicV2Audit.lean

Original public manuscript: https://hexagonmath.org/2612.07145v2. The independently compared immutable PDF hash is ee26dffc29b01ff466cd8be002b2c126293bfc3580c9ee7ef3a496fc46634117, manuscript source hash f3e4a0c17bd07376702703e71e337dcc966a2f5d9ff28ec7d3d916f31c5eb931. Source proofs and configuration are byte-identical to the author-locked input and the independent compile.

For a source-only serial replay in a fresh project directory, first provision the pinned Mathlib/dependency checkouts and cache using the included Lake manifest (e.g. `lake exe cache get`, from the pinned toolchain), then:

```sh
python3 verify_source.py
python3 replay_serial.py --packages "$(pwd)/.lake/packages"
```
This checks the exact dependency revisions and provides a strictly serial replay from local sources. For restricted memory use `--resume` only with a prior verified prefix created in the same directory. Do not use existing project .olean files as proof of a fresh replay.
