# Independent source replay (2026-12-27)

The pinned Lean 4.20.0 toolchain and exact Mathlib/dependency Git revisions were used on a Mac. In a new physical directory, no project-generated compiled objects existed at the start. Every one of the 237 source files in SOURCE-SHA256SUMS was elaborated from its exact source and checked by the Lean kernel, with one compiler per module in dependency order. Only the pinned upstream dependency cache was reused.

The run completed with **237/237 source modules and 716/716 embedded direct axiom checks**, including 682 distinct guarded declarations, and a separate final `lake env lean AuditFullPlanar.lean` check of 20 declarations. Every printed axiom set was contained in `{propext, Classical.choice, Quot.sound}`. The final run returned exit code 0. All source, independently generated object, and per-module compiler transcript hashes were rechecked. The proof covers the eight literal numbered results in the linked v1 paper and the required p=2 variation theorem, not any stronger result or peer review.

A transcript parser initially misread a valid Lean name ending in an apostrophe at module 220. The earlier 219 independently generated source/object/log hashes and each guard were revalidated, the affected module was compiled again using the corrected exact-name comparison, and the remaining modules and separate final audit all passed. No source theorem was changed and no development object was reused.

- COLD-REPLAY.log: recorded start/pass events and fixed dependency revisions from the actual run.
- COLD-REPLAY-MODULES.json: 237 independently checked source, generated object, and original compiler transcript SHA256 records.
- DIRECT-AXIOMS.log: the actual printed axiom lines grouped by module; intentionally omits compiler diagnostics with local absolute paths.
- FINAL-AXIOMS.log: exact separately run final audit transcript.
- SOURCE-SHA256SUMS: all 237 active Lean source files; CONFIG-PAPER-SHA256SUMS: pins and original public manuscript.
- replay.py: portable source-only reproduction script.

This is independent machine verification in a fresh project directory, not an assertion of independent human peer review.
