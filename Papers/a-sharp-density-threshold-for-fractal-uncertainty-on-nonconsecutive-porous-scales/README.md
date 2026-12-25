# R493: A sharp density threshold for fractal uncertainty on nonconsecutive porous scales

## Verified main theorem
- R493.paper_R493_upper : R493.PaperR493Upper
- R493.paper_R493_sharp : R493.PaperR493Sharp
- R493.paper_R493_main : R493.PaperR493Upper ∧ R493.PaperR493Sharp
- R493.paper_R493_sharp_literal_ratio : R493.PaperR493SharpRatio (explicit compactness, positive norm and actual ratio)
- R493.BF_single_scale_proved : actual Badalucco–Franchi single-scale estimate (external analytic theorem, proved afresh, not postulated).

Lean 4 v4.20.0; Mathlib pinned in lake-manifest.json. To independently build from a clean extracted source directory:
    lake exe cache get
    lake build R493
    lake env lean AuditR493MainComplete.lean
    lake env lean AuditR493UpperReceiver.lean
    lake env lean AuditR493Sharp.lean
If no binary cache is available, lake build compiles dependencies from the pinned source. No machine-specific paths are needed. For source integrity, shasum -a 256 -c SHA256SUMS (on GNU/Linux optionally sha256sum -c SHA256SUMS).
The default R493 umbrella imports every main proof module. It does not import any incomplete candidates; no custom axiom or sorry/admit. Standard Lean axioms only: propext, Classical.choice, Quot.sound.

## Numbered refinements
This package additionally includes unconditional actual V5 numbered chain, partial, survival and finite-count estimates. See NUMBERED_STATEMENT_AUDIT.md. Replay `lake build R493` then `lake env lean AuditR493Numbered.lean`.

## Verification

Independent project build and primary axiom audit passed on Lean 4.20.0. Main theorem (both directions) and all five additional numbered statements; exact V5 audit.

Authors: Yibo Peng, Haotian Tang, Zhihao Zheng (Beijing Normal University).

## Source integrity

Run `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`). Archived proof-audit outputs are in `audit/`.

One-command reproduction after elan is installed: `sh verify.sh`.
