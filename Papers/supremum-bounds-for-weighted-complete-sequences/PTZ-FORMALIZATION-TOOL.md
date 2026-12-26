# PTZ formalization tool: countable Hilbert-tail synthesis and actual coefficient-domain compactness

Reusable, kernel checked construction in R368:

1. Genuine closed tail subspaces and rank-at-most-one orthogonal defects.
   Split off the common tail intersection and choose an actual Hilbert basis.
   A countable index injection allows the combined basis to have at most two
   indices with any given natural label. The original Hilbert space may live
   in any universe.
2. Finite row approximation plus finite column incidence. The actual
   approximation operator maps to Mathlib ℓ², and a square-summable error with
   exact per-row geometrically decaying tolerance yields the strict operator
   bound sqrt(2δ²/3)<δ. Two-sided Neumann inversion is done by a genuine
   continuous-linear-operator series.
3. True ℓ∞ synthesis from a summable sequence of vector norms:
   `synthesisOperator` in ActualOperator. It acts on Mathlib `lp ... ⊤`,
   and `synthesis_norm_bound` controls its norm by the sum of synthesis
   vector norms. No bounded coefficient sequence is axiomatically given an
   output. `coefficientIso` in ActualCoefficientMap is the actual isometric
   coefficient embedding of the real coefficient domain.
4. The domain Banach proof reconstructs convergence from pointwise
   continuous scalar functionals and uniform Cauchy bounds. Compactness is a
   real norm limit of finite-rank maps, with compactness for each rank-one term
   proved using compact closed scalar balls (real or complex).

Use when formalizing perturbative frame/biorthogonal reconstruction or compact
weighted-domain embeddings. The tail basis lemma uses a complete sequence;
the synthesis bound itself requires only the summability of vector norms.
Do not equate the bounded coefficient domain with the ambient space and do
not assume dense definition: the repeated-basis example is a proven
counterexample. Distinguish extended infinity from the conditionally complete
real supremum on bounded data. Preserve inner-product convention carefully.
