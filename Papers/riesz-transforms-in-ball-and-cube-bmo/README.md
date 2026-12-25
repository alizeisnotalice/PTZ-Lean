# Riesz Transforms in Ball and Cube BMO — verified Lean 4 formalization

Published paper: [Hexagon 2612.07294v2](https://hexagonmath.org/2612.07294v2), Theorem 1.1. The actual full all-dimensional scalar and vector endpoint theorem, for both ball and cube bases and p=1,2, is formalized using the actual Euclidean Fourier Riesz operator, its local bounded-data extension modulo constants, true normalized Lebesgue oscillations, and Mathlib's complex L∞ quotient-space unit ball.

Main declarations: `R248.Actual.paper_R248_actual_Linfty` and `R248.Actual.paper_R248_main_unconditional`. See STATEMENT-AUDIT.md for the exact quantifier and operator map. This proves the sharp order sqrt(log(d+2)), not optimal numerical prefactors or an additional pointwise principal-value convergence theorem.

Source-only pinned Lean 4 v4.20.0, mathlib c211948581bde9846a99e32d97a03f0d5307c31e and inherited dependency commits in lake-manifest.json. No generated project objects are distributed. The source closure has 172 local modules plus umbrella. Independently rebuilt from the immutable source archive with no local project build artifacts or overlays, using the identical pinned upstream dependencies. All 6,957 build jobs completed (649.61 seconds wall); direct audit of 91 declarations completed (107.65 seconds wall), every one exactly [propext, Classical.choice, Quot.sound]. Both exit codes zero. The logs are included with local paths normalized.

Replay:
```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build R248
lake env lean AuditR248Full.lean
```

Do not change dependency pins. Cache retrieval supplies upstream Mathlib artifacts; the project source is recompiled. If cache fetch is unavailable, build the pinned dependencies from source. AuditR248Full prints the transitive axioms of paper statements and key mathematical dependencies. Independently compare exact manuscript version and statements; successful typechecking is not a substitute for checking this correspondence. Manuscript content has not been changed.
