# Supremum Bounds for Weighted Complete Sequences (R368)

Lean 4 package for the exact public submission [Hexagon 2612.07582v1](https://hexagonmath.org/2612.07582v1), *Supremum Bounds for Weighted Complete Sequences*, by Yibo Peng, Haotian Tang and Zhihao Zheng.

## Reproduction

Pinned Lean 4 v4.20.0 and exact Mathlib/dependency versions are specified by `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build R368
lake env lean R368/ActualAudit.lean
```

The `R368.lean` umbrella imports all the final declarations. The proof uses actual Mathlib inner product spaces, Hilbert bases, orthogonal projection, closed submodules, `lp` at exponents 2 and infinity, continuous linear maps, summable series, and compact operators. It does not assume a tail basis, reconstruction data, a lower bound, or compactness in the final main existential statement.

## Exact numbered statements

| Manuscript | Lean declaration | Scope |
|---|---|---|
| Theorem 1.1 | `R368.main_theorem`, `R368.exists_weightedReconData` | Every complete countable sequence in **any real or complex Hilbert space** (completeness of sequence is the closed linear span being the whole space); arbitrary A>0 and finite positive lower thresholds η_n. Finite positive weights w_n≥η_n, extended supremum bound on all x, absolutely summable synthesis vectors with total norm ≤1/√A, absolute reconstruction on actual bounded-coefficient domain. |
| Lemma 2.1 | `R368.exists_tailAdaptedBasis`, `R368.TailAdaptedBasis.card_labelFiber_le` / `card_labelLe_le` | Actual orthonormal Hilbert basis whose labels place its vectors in actual closed tail subspaces. At most two vectors with each label. Includes finite or empty bases. |
| Proposition 5.1 | `R368.coeffDomain_banach_and_compact` | For the same constructed weights/synthesis vectors, the actual coefficient-domain subtype, with its true supremum norm, is a Banach space; the actual bounded linear inclusion x↦x.val into H is compact. |
| All three together | `R368.paper_all_numbered` | Unconditional common existence statement obtaining the reconstruction witness and its actual compact Banach coefficient domain from the hypotheses of the paper. |

The paper indexes sequences and labels by positive integers. Lean uses naturals starting at 0, so its n corresponds to the paper's n+1 (and its finite partial sum over range N is exactly the first N paper terms). Lean's inner product is linear in the second argument; the paper uses linearity in the first. Thus Lean's `⟪f n, x⟫_𝕜` is the paper's `⟨x,f_n⟩`. The conjugation of approximation coefficients and the linear reconstruction are implemented with that convention. The basis index type is explicitly made countable and placed in Type 0 even for H in an arbitrary universe; the Hilbert space itself is not restricted to Type 0.

## Additional exact proof bridges

- `separableSpace_of_complete`, `tailDefect_eq_span_proj`, `mem_tailInf_of_orthogonal_defects` prove the actual tail decomposition and countability, rather than assuming a basis.
- `exists_tailApprox`, `TailApprox.card_col_le`, `TailApprox.tsum_err_sq_le` prove finite rows and columns with exact row-error squared sum ≤2δ²/3.
- `TailApprox.norm_diffOp_le_sharp`, `TailApprox.norm_errOp_lt` retain the original strict operator bound below δ, and the exact Neumann inverse and its bound appear in `norm_analysisInv_le`, `analysisInv_analysisOp`, `analysisOp_analysisInv`.
- `WeightedReconData.recon_error_le` gives the exact tail bound 2⁻ᴺA⁻¹/² times the true weighted supremum norm.
- `inCoeffDomain_iff_extended_finite`, `coeffNorm_ofReal_eq_extended` explicitly reconcile the actual real supremum on D∞ and extended-real supremum on all H.
- `synthesisOperator`, `coefficientIso`, `coefficient_synthesis` establish actual linear synthesis on the genuine Mathlib ℓ∞ space for every bounded coefficient sequence, norm ≤1/√A, the isometric coefficient map, and exact reconstruction.
- `WeightedReconData.lp_lower_bound` and `bcs_conjecture` express the simultaneous actual all-p lower estimate and Balazs–Corso–Stoeva semi-frame bound. `complete_of_lp_lower_bound` and `complete_of_sup_lower_bound` prove the converse.
- `repeatedBasis_complete`, `repeatedBasis_coeffDomain_trivial` explicitly implement the paper's repeated-orthonormal-basis example with η_n=n, proving that its coefficient domain is {0}. The other unnumbered illustrative orthonormal-basis proper dense-domain example is not separately stated here; the numbered results and proof bridges above are formalized.

## Public source lock

Both anonymous public source and PDF were downloaded successfully. Public `main.tex` exactly equals the accepted submission TeX, SHA-256 `43640a210dfc7fdf2582425e74f4f0ddacf2821198ff60d279da2b1e11267f13`. The public source ZIP SHA-256 is `26560002737fcdab2dd975b23fd30f1b33b14de665d97d33ab5d6b299de5af07`; public PDF SHA-256 is `c318f6d8e763997455bdb757dc3e34bfbd8eb74bf3354e53acc114c2ad424cdd`. The accepted upload source tree receipt records `c24b8b8ff9b0f23c09d58c1c00be47131c15adbdb11c0d60732e511249062885`. Exact public TeX and PDF were independently checked against the hashes above; neither is required for replay.

All original proof modules were independently rebuilt against pinned Mathlib. New actual receiver and audit modules extend the original source without changing the manuscript or its original mathematical statements.
