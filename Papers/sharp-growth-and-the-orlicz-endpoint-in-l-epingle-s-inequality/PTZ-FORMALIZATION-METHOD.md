# Candidate PTZ formalization method: sharpness witnesses with nonzero denominators and true norm specialization

An operator or variation lower estimate written as numerator ≥ c times denominator can be vacuous at denominator zero; a formalization audit should prove the explicit witness lies in the intended finite norm class with strictly positive input norm. An unweighted specialization should use the actual weight-one characteristic, its measure-density equality and true input norm identity rather than a new surrogate statement.

R256 concretely proves standard Gaussian eLpNorm positivity by contradiction: norm zero implies Gaussian-a.e. equality of identity to zero; Lebesgue absolute continuity with respect to the nondegenerate Gaussian then forces Lebesgue measure of (1,2) to vanish, impossible. Actual terminal Gaussian norm equality gives positivity and finiteness for every positive number of coordinates and the appropriate exponent. This yields a direct, nonvacuous matching sharp order endpoint theorem. For the upper bound insert actual constant weight one into the genuine weighted result, rewrite the actual A_p characteristic to 1, normalize withDensity 1, and use the exact Mathlib Lp norm identity.

Scope: these are actual-object auditing bridges, not proofs of martingale bounds or independent novelty claims. The core variation inequality is established separately.
Reproducer: R256/ActualPublicV3.lean and audits/R256PublicV3Check.lean. 
