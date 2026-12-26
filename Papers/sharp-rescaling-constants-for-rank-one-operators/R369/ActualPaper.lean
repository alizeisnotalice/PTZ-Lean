import R369.ActualDimension
import R369.ActualDensity
import R369.ActualGaussianExact
import R369.ActualOriginalNorms
import R369.ActualAttainment
import R369.ActualAmpOperator
import R369.ActualFrame
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

/-- The paper's countable real constant for the original Hilbert-space
unit-sphere sum, with no finite-dimensional hypothesis. -/
theorem theorem_1_1_real {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (m:ℕ→ℝ) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesC m ψ φ<⊤):
    seriesCost m ψ φ<⊤ ∧ (seriesCost m ψ φ).toReal≤(Real.pi/2)*(seriesC m ψ φ).toReal:=by
  have H:=countable_real_upper m ψ φ
  have hL:seriesCost m ψ φ<⊤:=H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  refine ⟨hL,?_⟩
  have H':=(ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h).ne H)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal R369.KReal_pos.le,show R369.KReal=Real.pi/2 from rfl] at H'

theorem theorem_1_1_complex {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F) (h:seriesC m ψ φ<⊤):
    seriesCost m ψ φ<⊤ ∧ (seriesCost m ψ φ).toReal≤(4/Real.pi)*(seriesC m ψ φ).toReal:=by
  have H:=countable_complex_upper m ψ φ
  have hL:seriesCost m ψ φ<⊤:=H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  refine ⟨hL,?_⟩
  have H':=(ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h).ne H)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal R369.KComplex_pos.le,show R369.KComplex=4/Real.pi from rfl] at H'

/-- Countable complex full cb result starting from precisely the
manuscript's unconditionally convergent vector series. -/
theorem proposition_4_1_countable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F)
    (h:∀ x:E,Summable (fun i=>rankOne (m i) (ψ i) (φ i) x)):
    ∃ hB:seriesCost m ψ φ<⊤,actualAmplifiedNorm m ψ φ hB=seriesCost m ψ φ:=
  ⟨(theorem_1_1_complex m ψ φ (unconditional_seriesC_finite m ψ φ h)).1,
    actualAmplifiedNorm_eq_cost m ψ φ _⟩

end
end R369.Actual
