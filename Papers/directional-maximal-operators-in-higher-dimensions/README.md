# Directional Maximal Operators in Higher Dimensions: A Counterexample and a Characterization
Public preprint: https://hexagonmath.org/2612.07154v2
Public TeX source SHA256: 2c71325fb33124a1af217950e0c6f0282cbc4b85462189563db10f87ed2ea245

## Lean 4
Pinned Lean: v4.20.0. Mathlib git commit:
c211948581bde9846a99e32d97a03f0d5307c31e (see lake-manifest.json).
The package contains 353 local source modules, the complete dependency closure of the
paper entry point and its direct audit. No compiled cache or internal research trace.

Clean reproduction:
```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean Directional/AuditFullPaper.lean
```

On macOS use `shasum -a 256 -c SHA256SUMS` if coreutils sha256sum is unavailable.

This is a standalone project within the paper directory. Do not combine its
local R17/R136/R324 dependencies with those of other paper directories.

## Scope
The actual main theorems A, B, C, D and all original numbered auxiliary statements
are mapped in PAPER-STATEMENT-CROSSWALK.md, with direct declarations and
precise mathematical scope. The actual finite ratio square theorem for every p>1
is extended from genuine dense Schwartz functions to actual all-data Lp operators
with index-independent scalar coordinates and the explicit square integral norm.
The topological Borsuk--Ulam principle is independently proved from actual
simplicial chains and Euclidean subdivision, not assumed as a custom axiom.
Actual circular tubes, real-volume and Haar transports, true orthonormal bases,
full complete-gap convention and actual projected-strip area limits are included.

Independent source-only clean replay on 2026-12-26: all 353 local source modules compiled from an empty project output directory. Direct kernel audit: 217 unique declarations. Each depends only on a subset of
propext, Classical.choice, Quot.sound; see DIRECT-AXIOM-AUDIT.txt.
No sorry, admit, custom axiom, unsafe/native_decide proof shortcut.
The final clean Linux replay used the official Lean 4.20.0 compiler, all nine
exact pinned dependencies, and no previous project proof binaries. See
[full replay log](verification/CLEAN-SOURCE-REPLAY.log) and
[direct axiom audit](verification/DIRECT-AXIOMS.log). All original
numbered manuscript results are accounted for. No assertion of independent
human peer review is made.
