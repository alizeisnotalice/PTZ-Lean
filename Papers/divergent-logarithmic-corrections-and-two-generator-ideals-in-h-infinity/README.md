# Divergent Logarithmic Corrections and Two-Generator Ideals in H∞

Manuscript identifier: [2612.07746v1](https://hexagonmath.org/2612.07746v1).

This standalone Lean 4.20.0/mathlib project formalizes the actual numbered statements. The original Version 2 proof package was independently rebuilt from a clean local source tree (2577 jobs, 32 transitive axiom checks using only propext, Classical.choice, Quot.sound). The accepted submission Version 6 has byte-identical five numbered statements. See [statement audit](STATEMENT-AUDIT.md) and [submission reconciliation](SUBMISSION-RECONCILIATION.md). The platform did not provide an anonymous public source download at the time of this reconciliation; exact submitted-source identity was confirmed from the receipt and the archived submission. This is formal verification of mathematical statements, not external peer review.

## Reproduce
```sh
sha256sum -c SHA256SUMS
lake exe cache get
LEAN_NUM_THREADS=1 lake build R427
lake env lean AuditR427Full.lean
```

The actual disk H∞ construction, finite template gate, radial row estimates (stronger constant 17), arbitrary finite matrix bound and infinite-output obstruction are verified; no new axiom or unproved analytic premise substitutes for the proof.
