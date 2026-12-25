# Cantor Contact and Maximal Functions of BV Data — verified Lean 4 formalization

Published paper: [Hexagon 2612.07292v2](https://hexagonmath.org/2612.07292v2). Both original numbered theorems (1.1 and 1.2) are formalized with actual Euclidean Lebesgue/BV/normalized Hausdorff semantics, including the cited positive-aperture BV dependency.

Final declarations:
- `R136.actual_R136_theorem_1_1`: all d≥1, α>0; uniform dyadic diffuse detachment and strict Cantor contact.
- `R136.actual_R136_theorem_1_2_jump`: all d≥2, α>0; true arbitrary signed BV data and vector singular-measure equality.
- `R136.actual_R136_theorem_1_2_threshold`: the exact universal W¹,¹ threshold α≥1 and uniform input-variation bound.
- `R136.actual_R136_positive_aperture_global_BV`: actual positive-aperture dependency, proved using the included R17 chain.

See STATEMENT-AUDIT.md for the exact paper-to-Lean correspondence. No extra external endpoint theorem parameter in the final statements. This establishes the cited BV dependency, not all other theorems of the R17 paper.

Source-only, Lean v4.20.0, Mathlib c211948581bde9846a99e32d97a03f0d5307c31e with inherited dependencies pinned in lake-manifest.json. The source closure contains 337 local source modules and two umbrella modules (339 Lean files). Independent source-only serial build using pinned upstream dependency artifacts (no precompiled local project artifacts or source overlays) completed 7,123 jobs in 955.96 seconds. The six direct transitive axiom audits completed in 10.53 seconds, all exactly [propext, Classical.choice, Quot.sound]. Both exit codes zero. No sorry, admit or custom axiom/constant declaration in local comment-stripped sources. Logs have local paths normalized.

Replay:
```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
LEAN_NUM_THREADS=1 lake build R136 R17
LEAN_NUM_THREADS=1 lake env lean R136/AuditEndpointBridge.lean
```

Do not change dependency pins. Upstream cache optional; local project sources must compile. No manuscript changes.
