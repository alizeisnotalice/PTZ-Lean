# R411: actual sharp cardinality bounds (Lean 4)

This package formalizes the three numbered main theorems of the approved R411 Version 8 manuscript, *Sharp Cardinality Bounds for Directional Maximal Operators*. It uses actual Euclidean spaces, operators, integrals, Lebesgue measures, real radii, Fourier multipliers, and pointwise maxima. It is **not** an implication from an assumed Chan hierarchy.

Source manuscript SHA-256 (Version 8/main.tex):
`8768ac14cf82fd69af33792f11a7c7ea86fd215e173a27e4a07ef869e3c75845`.

## Main endpoints

| Paper statement | Lean theorem | Lean proposition |
|---|---|---|
| Theorem 1.1 actual directional maximal averages, Hilbert transforms and maximal truncations, sharp Lᵖ powers for 1<p≤2, weak (1,1), all n≥3 and N≥1, a.e. principal values | `R411.verified_theorem_1_1` | `R411.PaperLineTheorem` |
| Theorem 1.2 actual direction-dependent Mikhlin multipliers including repeated/collinear labels, full Cⁿ half-line derivative and seminorm requirements, sharp cardinality power | `R411.verified_theorem_1_2` | `R411.PaperMikhlinTheorem` |
| Theorem 1.3 actual thin subspace averages, all k≥1 and m≥k+2, arbitrary nonempty positive scale sets, all N≥1, sharp Lᵖ and weak endpoints | `R411.verified_theorem_1_3` | `R411.PaperThinTheorem` |
| Three theorems together, no additional hypothesis | `R411.paper_R411_main_unconditional` | `R411.PaperR411MainTheorems` |

The literal theorem propositions are defined in `R411/ActualDirectional.lean`.
The common projection telescope used in the paper is implemented through
`R411.lemma_3_1_telescope`, `R411.actual_physical_telescope` and
`R411.actual_prefix_edge_energy`, with actual local operator bounds and
synchronous global crossing counts in the theorem assembly. The unnumbered
Section 8 extensions are also now independently source-verified:

- `R411.actualFixedHalfspace_section8_bound`: a common fixed offset for arbitrary labelled directions, uniformly in the real offset; no supremum over offsets is taken.
- `R411.actual_commonBV_section8`: actual common complex right-continuous bounded-variation multiplier, controlled by the left endpoint limit plus total variation times the sharp cardinality power. The proof uses actual spectral step approximations and strong L² convergence.

## Actual Chan construction (newly discharged geometry)

The following dependency chain is fully formalized:

- `chanDoubleSample_net`, `chanSampleVertexWeight_moment`, `chanUniform_net_vertex`: finite double-sampling range net and simultaneous actual ordered vertex first moment.
- `chanWeighted_net_vertex`, `chanSampleCutCost_choose`, `chanLocalWeightedNet`: arbitrary positive real weights by integer copies; vertex-sensitive local sample length; boundary penalty separated.
- `Arrangement.actualArrangement_counted`: actual affine-independent closed simplex triangulation of a bounded full-dimensional polyhedron, all interiors disjoint, no sample-plane strict crossings, explicit interior/boundary complexity.
- `Capacity.simplex_family_capacity`, `chanCapacityReceiver_actual`: generic separating projection, ordered ranks, consecutive bounded-capacity groups, midpoint slab cuts, constant number of nonzero actual facets, actual membership and disjoint interiors.
- `chanLocalCut_exists`, `chanPartitionReceiver`, `chanGlobalRefine_exists`: weighted strict crossing bounds, capacity refinement, finite multiplicative potential and deterministic global coordination.
- `chanRefinement_parameters`: chooses fixed b,m,p (dependent only on ambient dimension and arrangement constants) with p≤b^β/2; leading α is unchanged.
- `chanHierarchyLevels_exists`, `chanCross_recurrence_bound`, `chanMaxCross_actual`, `chanRaw_of_levels`: actual path-compatible synchronous hierarchy, every affine hyperplane, all arbitrary finite general-position points, and terminal leaves. Very small/empty label sets are separately covered by `chanRaw_small`.
- `actualChanRawHierarchy_proved` discharges the entire former finite Chan assumption and the prior actual analytic reductions therefore produce the unconditional three main methods.

All endpoints in `VerifiedTheorems.lean` depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. No custom axiom, sorry, admit, or target-equivalent external assumption is used. Intermediate conditional receivers are retained as honest internal abstraction layers, and the final endpoint proves all their required hypotheses.

## Reproduce

Requires Lean 4.20.0; mathlib 4.20.0 is pinned in lake-manifest.json to commit
`c211948581bde9846a99e32d97a03f0d5307c31e`. From this directory:

```sh
lake exe cache get
lake build R411
lake env lean AuditR411ChanFinal.lean
lake env lean R411/VerifiedTheorems.lean
lake env lean AuditSection8.lean
```

The sources are self-contained apart from pinned mathlib dependencies. Use
`shasum -a 256 -c SHA256SUMS` to verify the frozen source and audit files.

Independent clean replay in a separate source-only checkout: build completed 6969 targets; all 228 audited declarations (225 standard-dependent and 3 verified endpoints) are standard-axiom-only; see audit logs. The subsequent Section 8 extension was independently rebuilt from source: 194 umbrella components and the direct audit, 63 standard-only axiom guards; see `audit/section8-verification.md` and the accompanying logs. All 187 original dependency/configuration files remain byte-identical.
