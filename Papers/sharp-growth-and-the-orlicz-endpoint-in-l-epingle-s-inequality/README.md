# R256 — Sharp Growth and the Orlicz Endpoint in Lépingle's Inequality
Full actual Lean formalization of public Hexagon 2612.07283v3. The public source and PDF were obtained independently; source-lock/SOURCE-LOCK.md records hashes. The two numbered theorem blocks are byte-identical to the prior independently developed local V4 mathematical statements. All original actual modules are retained byte-identically; ActualPublicV3 adds exact unweighted specialization and nonvacuous finite Gaussian norm witnesses.

## Exact numbered mathematical contents

| Public statement | Actual kernel declarations |
|---|---|
| Theorem 1.1, weighted strong Lp and unweighted weak-1, r>2 | R256.Actual.actual_R256_growth_weighted, actual_R256_growth_weak and actual_R256_complex_growth_weighted, actual_R256_complex_growth_weak. Every separable real or complex Hilbert space, arbitrary discrete filtration on arbitrary probability spaces (indeed finite measure), Bochner-integrable input, all p>1 for strong bounds, a.e. positive finite A_p weights with finite characteristic, arbitrary time horizon. Actual weighted output norm, true extended conditional expectations, gamma_p=max(1,1/(p−1)), A_r=sqrt(log(2+1/(r−2))). The finite weighted Lp input hypothesis is exactly the nontrivial norm domain. |
| Theorem 1.1, optimal unweighted order near r=2 | actual_R256_growth_unweighted, actual_public_growth_lower, actual_gaussian_growth_norm_lower: the true unweighted upper and both matching strong/weak lower estimates for genuine finite independent Gaussian increments, with explicit positive p-dependent lower coefficient and positive finite denominator. The near-endpoint range exp(16)+201≤1/(r−2) is sufficient for the exact asserted asymptotic order. g_coordinates_independent, g_coordinate_law, g_partial_condExp, gaussian_terminal_eLpNorm identify the concrete Gaussian product probability and conditional-expectation martingale. |
| Theorem 1.2, critical Orlicz weighted and weak estimates | actual_R256_endpoint_weighted, actual_R256_endpoint_weak, actual_R256_complex_endpoint_weighted, actual_R256_complex_endpoint_weak. All original weight, Hilbert and filtration quantifiers as above. The Luxemburg gauge is the actual integral Psi_1, finite partitions count increments with multiplicity, and extension over all finite horizons is actual monotone supremum. actual_R256_endpoint_unweighted is the precise w=1 specialization. |
| Theorem 1.2, failure for every 0≤α<1 | actual_gaussian_orlicz_norm_failure. For every α in the stated range, every p≥1 and every finite prospective bound K, a true finite Gaussian product example violates BOTH the prescribed strong and weak bounds. |

## Actual objects

ActualVariation defines the genuine supremum over all strictly increasing finite time partitions. ActualLuxemburg defines the modular sum with one copy for each increment, infimum over all real b>0 satisfying the actual modular inequality, and the supremum over partitions; a rational approximation theorem proves measurability. ActualWeights defines the extended positive conditional expectation by monotone truncation and the actual A_p essential-supremum product; ActualWeightRepresentative proves invariance under a.e.-representative replacement. ActualNorms uses the literal strong norm (integral to the 1/p power) and weak-L1 strict-tail supremum, and actual_R256_input_LpNorm_eq / L1_norm_eq match Mathlib norms. The interval integral Orlicz gauge is the stated log-log function; its comparability and scaling bounds are proved. Independent expanded definitions and headline declarations appear in the audit.

## Proof-route fidelity and scope

The source proves the numbered conclusions by an actual discrete Hilbert-martingale approach. It establishes the critical strong L² bound via a fair-bit predictable energy clock, actual Gaussian-type window tail, genuine finite dyadic transition approximation and arbitrary filtration by nested finite measurable atom approximations; then actual Gundy decomposition gives weak-L1, and actual sparse stopping/Bayes/weight exhaustion yields the weighted bound. The genuine Gaussian examples prove sharp growth and critical failure independently. The result is unconditional, not the older model with a Hypothesis/receiver left as a premise. This proof does NOT claim a separate formalization of Brownian existence, stochastic integral, Itô formula or the manuscript's alternate continuous DDS interpolation and time-change derivation; the discrete proof replaces these while proving the exact same two numbered results and quantitative constants. See historical coverage notes under source-lock for full dependency mapping and prior credit (earlier partial status paragraphs superseded by the final section). No manuscript changes, external Lean assumptions or claim of novelty.

## Reproduction

Lean v4.20.0; Mathlib c211948581bde9846a99e32d97a03f0d5307c31e. All package revisions pinned in lake-manifest.json.

    lake exe cache get
    lake build R256
    lake env lean audits/R256ActualCheck.lean
    lake env lean audits/R256PublicV3Check.lean
    shasum -a 256 -c SHA256SUMS

The 100 inherited modules are byte-identical to the previous successfully built and 391-entry audited lane-A source; the old direct audit output is included and precisely labeled inherited. The new module and updated umbrella were directly rebuilt with that identical base, and the new explicit statement/axiom audit performed now. Root will independently rebuild the source-only package in its clean workspace before any release. No binary cache is included.
