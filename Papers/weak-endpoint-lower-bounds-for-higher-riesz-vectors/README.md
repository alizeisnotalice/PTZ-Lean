# R356 — Weak Endpoint Lower Bounds for Higher Riesz Vectors

Source formalization of the **published Hexagon 2612.07585v1** manuscript:
https://hexagonmath.org/2612.07585v1 . The matching submission source has TeX SHA-256 `d5da5ecc8e958a75d20267a39c26e8b982f26b9ac2931aeee2ea8a7d1839bc61`
and the unstamped submission PDF has SHA-256 `8ea19c3f17c7b8a13eb90ce6986a59d03d15b3a23e6dcc50ffc4f66f43c35995`.
The actual publicly stamped Hexagon v1 PDF independently checked has SHA-256 `429fc706ec6a0bb0c3a5cbd2991d814d05ebea9153713473c686b0a70bf2f5ce`. This package does not alter the manuscript or claim an independent referee review.

## Reproduction

Install Lean v4.20.0 via elan. From this directory, with the pinned
`lake-manifest.json` retained:

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build R356
lake env lean AXIOM_AUDIT.lean
```

The source-only archive contains the entire recursively discovered project-local
dependency closure of the umbrella, including reused R248/R245/R493 sources;
mathlib is pinned by the manifest to commit
`c211948581bde9846a99e32d97a03f0d5307c31e`. There are no uncommitted cache artifacts,
compiled proof substitutes, generated certificates needing trust, or separate
private dependencies. `SHA256SUMS` verifies the exact source files.

## Mathematical scope

- Genuine harmonic homogeneous polynomials on Euclidean space, actual
  probability surface measure, normalized arbitrary real orthonormal bases,
  the addition identity, physical Riesz kernel and true geometric principal
  values. The Fourier normalization is proved via Gaussian time regularization
  and the genuine Bochner/Fourier integral, with its Lorentz/weak endpoint test
  on the real smooth compactly supported class and actual complex L²
  realization. The real tests in particular give the same lower bounds for
  any convention allowing complex tests. No weak comparison to a bounded
  principal-value norm is asserted.
- All four printed results: Theorem 1.1, Lemma 2.1, Proposition 4.1,
  Proposition 5.1. The fixed-degree Gamma asymptotic and the two claimed
  dimension-divergence consequences are included; sharp scalar order refers
  to the kernel point-mass test, not the scalar operator norm.
- The unnumbered Section 3 actual distinct-coordinate polynomials, moment
  calculation, L² contraction, physical weak bounds, leading factor and
  ordered/unordered multiplicity scaling are included.
- Proposition 5.1 is proved through the actual unit-ball input and exact
  output-energy inequality for each of the three physical operators, uniformly
  over the entire printed p range and every normalized orthonormal basis in
  a selected dimension. The selected dimension is ceil(1/(p−1))+1 rather
  than the manuscript's ceil, retaining all inequalities and ensuring d≥3.
  The proof is a lower bound and does not require that the operators have
  finite global norms. Every ordinary bounded Lp realization agreeing with the
  physical kernel off the support must satisfy this certificate.

See THEOREM_MAP.md for exact declaration-level correspondence and proof-route
differences. AXIOM_AUDIT.lean checks the real endpoints and major dependencies,
not only numerical or parameterized algebra.

Root independent clean build including 6881 jobs succeeded in 377.04 s; all 46 direct standard-axiom audits succeeded in 45.70 s. See STATEMENT-AUDIT.md and VALIDATION.md.
