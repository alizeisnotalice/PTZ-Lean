# Endpoint Bounds for Regular Polygon Multipliers — verified Lean 4 formalization

[Published paper, Hexagon 2612.07290v2](https://hexagonmath.org/2612.07290v2). The actual full-paper main statements are verified:

- `R210.Actual.paper_R210_theorem_full_Lp`: for every N≥3 and rotation, literal regular polygon convex hull; actual whole-space L4 and L4/3 Fourier multipliers, equal operator norms, sharp order log(2+N).
- `R210.Actual.paper_R210_lemma_2_1`: both rotating translated finite maximal and weighted convolution L² bounds.
- `R210.Actual.paper_R210_proposition_3_1_full`: actual whole L4 family of centered oblique halfspace-cut multipliers and square estimate, arbitrary widths, centers and supported smooth spectra with the stated kernel bound.

Lean 4.20.0 and Mathlib c211948581bde9846a99e32d97a03f0d5307c31e plus eight dependencies pinned. 123 local source files. Independent clean source-only build 6,906 jobs in 398.77 seconds, and 35 direct axiom audits in 39.40 seconds, both exit zero. Every audited declaration depends only on the three standard Lean axioms. See the statement correspondence and logs. Formal verification is not external peer review.

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
LEAN_NUM_THREADS=1 lake build R210
LEAN_NUM_THREADS=1 lake env lean Audit.lean
```

No local compiled proofs are provided. The earlier conditional source is preserved in the Git history at [previous commit](https://github.com/alizeisnotalice/PTZ-Lean/tree/084c94d8892cf2afff008c6cd15c1acab53069c9/Papers/endpoint-bounds-for-regular-polygon-multipliers); it is no longer used as the proof of the numbered results.
