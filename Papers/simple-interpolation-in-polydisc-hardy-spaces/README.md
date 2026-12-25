# R466: Simple interpolation in polydisc Hardy spaces, Version 5
Independent actual-object Lean 4 proof package for the primary positive theorem and both propositions. See STATEMENT-AUDIT.md for source correspondence, precise definitions and external-citation boundary. The cited earlier negative construction is not claimed as a new proof; its manuscript power/dimension transfer is formalized.

## Reproduce
Install Lean through elan, then run:
```sh
lake exe cache get
lake build R466
lake env lean AuditR466.lean
```
The supplied lake manifest pins all actual dependencies; verify exact revisions before building. In an existing pinned mathlib cache, simply build without updating. Optional exhaustive audit: `lake env lean AuditAllR466.lean`. No source files of the private manuscript or research logs are included. No compiled binary is required.

## Verification

Independent project build and primary axiom audit passed on Lean 4.20.0. All original positive results: Theorem 1.1 and Propositions 5.1 and 6.1; earlier external Chalmoukis–Dayan negative example is identified as a cited premise in the independent transfer remark.

Authors: Yibo Peng, Haotian Tang, Zhihao Zheng (Beijing Normal University).

## Source integrity

Run `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`). Archived proof-audit outputs are in `audit/`.

One-command reproduction after elan is installed: `sh verify.sh`.
