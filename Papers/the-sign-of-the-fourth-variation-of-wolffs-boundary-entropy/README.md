# The sign of the fourth variation of Wolff's boundary entropy

Yibo Peng, Haotian Tang, Zhihao Zheng. [Hexagon 2612.02080v1](https://hexagonmath.org/2612.02080v1); original public Lean source pinned to [Wolff quartic v1.0.0, e346ce78a2b77bb59dd390ad8b707000771ad8fd](https://github.com/alizeisnotalice/wolff-quartic-lean/tree/e346ce78a2b77bb59dd390ad8b707000771ad8fd). The Lean source and its declaration-audit files are byte-identical to that release.

## Verified scope (two original numbered theorems)

- Theorem 1: `WolffQuartic.lvv_secondConjecture_integrable`, real nonzero smooth compactly supported odd velocity in every horizontal dimension m≥2, cubic integral zero, fourth integral strictly negative, with actual one-sided Poisson extension derivative and absolute cubic integrability.
- Theorem 2: `WolffQuartic.radialFeedback_limit_pos`, every nonzero smooth compactly supported velocity and every smooth radial cutoff equal to the quadratic on the unit ball, exact physical feedback limit and strict positivity; `exists_positive_originalFeedback` supplies the positive test.

The formalization starts with the actual boundary integral formulas in the paper; identification with moving-boundary shape derivatives and implications for Wolff snowflake dimensions use the cited published mathematics as the manuscript states, not additional formalized shape-derivative theorems. Both numbered integral statements have been independently verified; see the [original theorem correspondence](paper/FORMALIZATION.md) and [independent exact statement audit](verification/PaperCheck.log).

## Independent verification

December 26, 2026: independent clean source-only compilation of 23 proof modules, umbrella and four check modules; 39 direct standard-axiom queries, all either axiom-free or use only `propext`, `Classical.choice`, `Quot.sound`; nine separately formulated statement audits and radical/table checks passed. Final `leanchecker -v --fresh WolffQuartic.Primary` returned 0 in 260.85 seconds. No preexisting local proof objects used. [Result with pins](verification/ROOT-RESULT.json), [full run](verification/fresh-replay.log), [axioms](verification/Axioms.log), [fresh kernel replay](verification/leanchecker-fresh.log). This is not external peer review or Palomar registration.

## Reproduce

Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned with the original nine-package Lake manifest. From a fresh copy of this paper directory, run:

```sh
lake exe cache get
lake build
lake env lean checks/Axioms.lean
lake env lean checks/Table.lean
sh checks/run_theorem_audit.sh checks/PaperCheck.lean
lake env leanchecker -v --fresh WolffQuartic.Primary
```

`SHA256SUMS` covers the delivered files; `verification/ORIGINAL-SHA256SUMS.txt` retains the original public release manifest (the old README and historic logs differ from or are omitted in this mirror, but all Lean sources and executable check files are exact).
