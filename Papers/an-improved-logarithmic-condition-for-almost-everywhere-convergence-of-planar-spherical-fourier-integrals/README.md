# An Improved Logarithmic Condition for Almost Everywhere Convergence of Planar Spherical Fourier Integrals

Lean 4 formalization of [Hexagon 2612.02412v1](https://hexagonmath.org/2612.02412v1), by Yibo Peng, Haotian Tang and Zhihao Zheng. The included PDF is the unchanged public v1.

## Verification status

**Verified (2026-12-27).** All eight numbered results and the necessary p=2 variational Fourier theorem passed independent fresh-source Lean kernel verification: 237/237 source modules, 716/716 embedded axiom checks (682 distinct guarded declarations), and a separate final 20/20 direct checks. Only standard axioms were used. See [verification record](VERIFICATION.md), [cold replay](COLD-REPLAY.log), [direct axioms](DIRECT-AXIOMS.log), and [final audit](FINAL-AXIOMS.log).

## Statement coverage

The abstract proposition types in the source are accompanied by actual unconditional proofs. The entry module is `PlanarFourier.lean`; `AuditFullPlanar.lean` prints the axioms of the principal results and analytic bridges. The crosswalk below refers to the literal numbered statements in the included public manuscript.

| Original | Lean declaration (namespace `PlanarFourier`) | Scope |
|---|---|---|
| Theorem 1.1 | `manuscriptThm11` | Every ε > 0 and integer J ≥ 1; arbitrary annular L² input, all integer cutoffs from 0 through 2ᴶ. |
| Corollary 1.2 | `manuscriptCor12_smooth` | Localized smooth compactly supported cutoff condition or global logarithmically weighted Fourier-energy condition; almost-everywhere convergence through all positive real radii. |
| Proposition 2.1 | `manuscriptProp21_actual` | Every σ > 0, j,K ≥ 1; arbitrary independent lists of at most K mesh indices on each square; actual annular L² input. |
| Lemma 2.2 | `manuscriptLemma22_actual` | All r > 2, actual sector-restricted L² inputs, finite increasing variation (including first jump). |
| Lemma 2.3 | `manuscript_lemma23` | Weighted angular projections and reciprocal lattice-weight sum, with a common constant. |
| Proposition 3.1 | `manuscriptProp31` | Arbitrary measurable density-controlled set and L² Fourier input supported in the specified radial band, all original scales. |
| Lemma 5.1 | `lemma51_dyadic_ae` | Almost-everywhere convergence of dyadic spherical Fourier integrals for every L² input. |
| Lemma 5.2 | `lemma52_unit_intervals`, `actualUnitEnergy_literal` | Unit-interval maximal differences for L² data on every positive-radius ball; exact supremum over all real radii. |

The sectorial variation proof also formalizes the (p=2, r>2) case of the variational Carleson estimate of Oberlin, Seeger, Tao, Thiele and Wright (JEMS 14 (2012), 421–464; [DOI 10.4171/JEMS/307](https://doi.org/10.4171/JEMS/307)) as `PlanarFourier.OST.actualVariationCarleson`. The final proof uses this actual theorem, not a proposition assumed as an axiom. Comments in intermediate receiver modules describe the obligations of those modules before they are discharged in the final assembly. No stronger all-(p) variational theorem is claimed.

## Reproduction

Lean is pinned to **4.20.0**, Mathlib to commit `c211948581bde9846a99e32d97a03f0d5307c31e`. The other eight dependency revisions are fixed in `lake-manifest.json`. Use the official toolchain and the exact upstream dependency caches; do not update the manifest. All 237 local modules are source-only.

The serial replay script uses Python 3.9 or newer and Elan. In a separately provisioned checkout with the same locked dependency revisions and compiled upstream libraries (for example, prepared with `lake exe cache get`), give the path to its `.lake/packages` directory. Do not provide any local project object directories.

```sh
python3 replay.py --check-only
python3 replay.py --packages /path/to/pinned/.lake/packages --run-dir /path/to/new-replay
```

The replay directory must not already exist. The script verifies source and configuration hashes, exact upstream Git revisions, a clean tracked dependency checkout, and toolchain version; it creates a fresh source copy and object directory, sets an explicit import path consisting only of that fresh object directory and pinned upstream objects, and compiles every local source module in topological order with `lean -j1`. It records a separate log per module, checks every embedded `#print axioms` in source order and rejects proof-gap warnings, errors, missing guards, and axioms outside `propext`, `Classical.choice`, and `Quot.sound`.

For an ordinary Lake build from a fresh checkout with the required upstream cache:

```sh
lake build PlanarFourier
lake env lean AuditFullPlanar.lean
```

The serial source-only replay is the more explicit check of all local modules and all embedded audit commands. The supplied source hashes are `SOURCE-SHA256SUMS`; the three dependency configuration files and the original public PDF are covered by `CONFIG-PAPER-SHA256SUMS`.
