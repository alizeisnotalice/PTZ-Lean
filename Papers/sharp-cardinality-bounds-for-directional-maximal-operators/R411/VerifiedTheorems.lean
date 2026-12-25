import R411.ChanFinal
namespace R411

/-- Exact actual statement of paper Theorem 1.1: all three operators,
all finite nonzero direction sets, all n≥3, N≥1, 1<p≤2 and weak (1,1),
including lower witnesses and almost-everywhere principal values. -/
theorem verified_theorem_1_1 : PaperLineTheorem := paper_R411_main_unconditional.1

/-- Exact actual statement of paper Theorem 1.2: direction-dependent
Mikhlin multipliers with the stated seminorms, including sharpness. -/
theorem verified_theorem_1_2 : PaperMikhlinTheorem := paper_R411_main_unconditional.2.1

/-- Exact actual statement of paper Theorem 1.3: thin positive
subspace averages in every codimension ≥2, with arbitrary nonempty
positive radius sets, lower witnesses and weak (1,1). -/
theorem verified_theorem_1_3 : PaperThinTheorem := paper_R411_main_unconditional.2.2

#print axioms verified_theorem_1_1
#print axioms verified_theorem_1_2
#print axioms verified_theorem_1_3
end R411
