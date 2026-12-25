# High-dimensional convex Wigner cutoffs — R506

Lean formalization of Theorem 1.1 (both parts) of the R506 manuscript (Version 5 retains the same mathematical theorem as Version 3),
and of its sharp-threshold obstruction for smaller volume powers.
The namespace is `PTZ.R506`. The original mathematical revision used for comparison has
SHA-256 `f7bfeeebacbecd5426a8f269da7c8750babdf77a3ad0e55ed8736d5cbb9390bf`.

## Reproduce

Install `elan`, Git and Python 3. With network access for the pinned dependencies,
unpack the source into a fresh directory and run:

```sh
sh run-check.sh
```

The first build fetches the dependencies and their mathlib object cache;
it does not fetch project proofs or prebuilt R506 objects. All R506
proofs are in this archive. To check the archive's files before building,
run `shasum -a 256 -c SHA256SUMS`. The Lake lockfile pins all dependencies:
Lean 4.20.0 and mathlib tag v4.20.0, commit
`c211948581bde9846a99e32d97a03f0d5307c31e`.

## Statements

* `theorem_1_1` gives, for **each integer d ≥ 4**, fixed c>0 and R₀≥1 and, for
  **each real R≥R₀**, a compact convex E and an actual complex Schwartz
  function f with ∫|f|²=1. E contains the closed ball of radius R−10⁻⁴R⁻³ and lies
  inside the closed ball of radius R; its signed Wigner integral is at least
  c R^(d−7/2).
* `theorem_1_1_analytic` gives the same gain with inner radius R−2·10⁻⁴R⁻³
  and a globally real-analytic defining function with regular level zero
  and strictly positive Hessian on every nonzero tangent vector.
* `critical_volume_family` proves the lower bound c |E|^((2d−7)/(4d)) for the
  analytic family at **each** sufficiently large real R.
* `no_volume_loss` produces, for **every** real δ<(2d−7)/(4d) and M>0, an
  analytic positively curved compact convex E and a normalized Schwartz f with
  M |E|^δ < I_E(f,f). This includes δ=0 and negative δ.
* `audit/PaperStatement.lean` restates the quantifiers, normalization, radii,
  precise 2π signed Fourier integral, and curvature condition independently.

See `AUDIT.md` for the proof path and precise interpretation of the spectral
wording. No assertion concerning d=2,3, optimal growth, or priority is made.

## Verification

Independent project build and primary axiom audit passed on Lean 4.20.0. Theorem 1.1 ordinary and analytic strictly positively curved versions; two volume-power corollaries. Exact signed Wigner quadratic form, not a separate Weyl operator spectral theory.

Authors: Yibo Peng, Haotian Tang, Zhihao Zheng (Beijing Normal University).

## Source integrity

Run `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`). Archived proof-audit outputs are in `audit/`.
