import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Genuine canonical Gaussian finite-dimensional projective limit.
Continuous modification and strong Markov are separately required,
not supplied by definition. Draft source. -/
noncomputable section
open scoped ENNReal NNReal
namespace Caloric.Actual
open ProbabilityTheory MeasureTheory Set Filter

abbrev RawBrownian := ℝ≥0→ℝ

def rawBrownianMeasure : Measure RawBrownian :=
  MeasureTheory.projectiveLimit BrownianReal.projectiveFamily
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure rawBrownianMeasure := by
  unfold rawBrownianMeasure
  infer_instance

def rawEval (t : ℝ≥0) (ω : RawBrownian) : ℝ := ω t

theorem rawEval_measurable (t : ℝ≥0) : Measurable (rawEval t) :=
  measurable_pi_apply t

theorem rawBrownian_preBrownian : IsPreBrownianReal rawEval rawBrownianMeasure := by
  constructor
  intro I
  refine ⟨(Measurable.aemeasurable ?_),?_⟩
  · exact measurable_pi_iff.mpr (fun i=>rawEval_measurable i)
  · exact MeasureTheory.isProjectiveLimit_projectiveLimit
      BrownianReal.isProjectiveMeasureFamily_projectiveFamily I

theorem rawBrownian_increment_law (s t : ℝ≥0) :
    HasLaw (fun ω=>rawEval s ω-rawEval t ω) (gaussianReal 0 (nndist s t))
      rawBrownianMeasure :=
  rawBrownian_preBrownian.hasLaw_sub s t

theorem rawBrownian_zero_ae : ∀ᵐ ω ∂rawBrownianMeasure,rawEval 0 ω=0 :=
  rawBrownian_preBrownian.eval_zero_ae_eq_zero

end Caloric.Actual
