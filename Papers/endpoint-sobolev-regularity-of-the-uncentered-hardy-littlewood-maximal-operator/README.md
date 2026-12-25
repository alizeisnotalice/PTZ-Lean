# Endpoint Sobolev Regularity of the Uncentered Hardy–Littlewood Maximal Operator

[Published paper, Hexagon 2612.07139v2](https://hexagonmath.org/2612.07139v2). Verified Lean 4 proofs of the three original numbered main theorems.

- Theorem 1.1: `R17.actual_aperture_BV`, `R17.actual_ball_W11_endpoint` (actual signed BV and W¹,¹ inputs, all dimensions d≥2, uniform on compact positive aperture intervals).
- Theorem 1.2: `R17.original_theorem_1_2` (actual joint strong endpoint continuity and existence of output gradients).
- Theorem 2.1: `R17.actual_general_full_BV` and `R17.rawGeneralBand_clean` (arbitrary nonempty indexed body/density families, signed BV, all positive intervals, total and singular variation, exact local triple-cube estimate, strong q bound).

The source-only proof contains 433 dependency modules plus umbrella and audit (435 Lean files). Lean 4.20.0 and Mathlib c211948581bde9846a99e32d97a03f0d5307c31e and inherited dependency revisions are pinned. An independent clean source-only build with the pinned upstream cache completed successfully (7,218 jobs, 1,314.53 seconds). All 25 direct axiom audits completed successfully (29.52 seconds) with precisely `[propext, Classical.choice, Quot.sound]`. The numbered statements were compared separately with the published paper; this is not a claim of external peer review.

## Reproduce

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
LEAN_NUM_THREADS=1 lake build R17
LEAN_NUM_THREADS=1 lake env lean Audit.lean
```

Do not change the dependency pins. The upstream cache is optional; no compiled local proofs are provided. See STATEMENT-AUDIT.md, AXIOMS.txt and ROOT-CLEAN-*.log.
