import R493.BFAssembly
import R493.BFAmplifierActual
import R493.SharpAnalytic
namespace R493
/-- The full paper's sufficient implication, with all actual hypotheses
and all real/global/dyadic-scale quantifiers, unconditionally. -/
theorem paper_R493_upper : PaperR493Upper :=
  paper_R493_upper_from_amplifier actual_BFAmplifier

/-- Both directions of the main sharp density threshold. -/
theorem paper_R493_main : PaperR493Upper ∧ PaperR493Sharp :=
  ⟨paper_R493_upper,paper_R493_sharp⟩

/-- The external BF single-scale continuation estimate is now also an
actual kernel-proved theorem, not an assumed analytic receiver. -/
theorem BF_single_scale_proved (d : ℕ) (hd : 1 ≤ d) (ν : ℝ)
    (hν : 0 < ν) (hν' : ν < 1/4) :
    ∃ c C H delta : ℝ,0 < c ∧ 0 < C ∧ 0 < H ∧ 0 < delta ∧ delta < 1/16 ∧ BFLocalEstimate d ν c C H delta := by
  obtain ⟨cA,hcA,hA⟩ := actual_BFAmplifier d hd
  exact bfLocal_from_amplifier d ν cA hd hν hν' hcA hA
end R493
