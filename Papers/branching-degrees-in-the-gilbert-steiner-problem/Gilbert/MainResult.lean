import Gilbert.BranchConsequence
import Gilbert.JointLowerActual
noncomputable section
namespace GS
/-- An actual star optimizes against all finite competitors at the chosen
rounded cardinality uniformly in the two parameters. -/
theorem joint_realizations : JointRate.targetRealized := JointLower.actual_target_realized
/-- All components of Theorem 1.2 with admissible exponents at every index. -/
theorem theorem_1_2_admissible : jointTarget := JointRate.of_target_realized joint_realizations
/-- Theorem 1.2 of Version 2. The limits are joint with no relation
between the rates. A finite number of inadmissible initial exponents is harmless. -/
theorem theorem_1_2 : fullJointStatement := all_joint_sequences theorem_1_2_admissible
/-- The direct consequence concerning arbitrary optimal branching degrees. -/
theorem unrestricted_branch_exponential_lower :
    ∀ ε:ℝ,0<ε → ∀ᶠ d:ℕ in Filter.atTop,∃ p∈Set.Ioo (1/2:ℝ) 1,∃ n∈branchDegrees d p,
      Real.exp ((1/2-ε)*(d:ℝ)) ≤ (n:ℝ) :=
  exponential_branch_witnesses_of_joint theorem_1_2
end GS
