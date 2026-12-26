# R427 exact submission reconciliation

Hexagon submission receipt 2612.07746v1; receipt emailStatus accepted.
Submitted source tree SHA256 603c89134f98e910978f7b6c52bb82cd09963c44cb4ac8dfe62ff200fa2beb59.
Submitted main TeX SHA256 e35b52121db590e36ef68b4038b2858849d85a0a9f3c19755af95389e07d7115, byte-identical to Desktop Version 6
and the final submission archive. Previously independently formalized and
replayed Version 2 TeX SHA256 98d55e6eaf6e7510816c958fd9a670d7f6edef471960ec33248dea079b8412f9.

Anonymous /src and /pdf requests currently return the Hexagon sign-in
page, not a public source archive or PDF. This seal therefore identifies
the exact accepted submission by receipt and its local submitted source;
it does not claim independent public-download verification.

All five actual numbered statement blocks in Version 2 and the final
submission are byte-identical:

| Item | V2 line | Submitted line | Statement SHA256 | Status |
|---|---:|---:|---|---|
| theorem thm:main | 87 | 87 | 11caef836aaa0a85c52fa793d8793c34c8958b89c1b42dd84b7312f281d8a23a | byte-identical |
| lemma lem:gate | 166 | 171 | 9a0ecb909173926eceea06503f5de67de061e73731986b80e0a7074fd2e46f2c | byte-identical |
| theorem thm:radial | 345 | 411 | 42b1a5d4c01da0cc85b0f2f788693626f5dc17e2dcc9e2cdc21a316a9a280bb4 | byte-identical |
| theorem thm:matrix | 429 | 523 | 768af60a65e68b6ebf50ce72fbad9bf351606cd1e9ff4c20e00b825cda17cda2 | byte-identical |
| proposition prop:infinite | 481 | 582 | f71d38d632cc5dba05cac3b6449cde502cdae9894b1aafbe8ae82e00ada53c45 | byte-identical |

The V6 changes are proof expansions: monotone crossings and geometric
tail estimates; ring-ratio and reciprocal-error calculations; circle
parametrization and signed residue contribution; quantitative finite
template selection from the divergent integral; explicit half-plane
localization and two-way translation feasibility; compressed Toeplitz
and profile-layer details; weighted Cauchy–Schwarz for matrix order.
These do not change the original object domains, hypotheses, constants,
quantifiers, or conclusions. They are covered by the existing genuine
actual template, signed ring, analytic global gluing, actual Hardy row
multiplier/coefficient profile and matrix order proofs mapped in
STATEMENT-AUDIT.md. The alternative formal proof is stronger (17 versus
20 radial bound) and constructs the Leech factorization rather than
assumes it. No new numbered claims.

The immutable source package was previously independently replayed in a
separate clean root checkout (2577 Lake jobs, 32 #print axioms standard-only).
INDEPENDENT-ROOT-REPLAY.log and INDEPENDENT-ROOT-AXIOMS.log are copies of
those verified logs. No source theorem was changed during reconciliation.
All original frozen source hashes were verified independently. The audit
does not infer correctness from an old compile alone: it checks exact
statement identity and the genuine actual-object declarations.

The public repository push, if still required, remains with the root
agent. No publication or manuscript revision was made here.
