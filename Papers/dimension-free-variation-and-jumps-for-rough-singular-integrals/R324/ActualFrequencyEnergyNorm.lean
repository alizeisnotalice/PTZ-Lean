import R324.ActualCircularEnergySpatial
import R324.ActualAngularSymbolLinearity
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def frequencyEnergyNorm (S:Finset ℤ)(K:Circle→ℂ)(ξ:Plane):ℝ≥0∞:=
  (∑j∈S,frequencyCircularEnergy K ((2:ℝ)^j) ξ)^(1/2:ℝ)
def shortFrequencyMeasure (S:Finset ℤ):Measure (ℤ×ℝ):=
  (Measure.count.restrict (↑S:Set ℤ)).prod (volume.restrict (Ioc (1:ℝ) 2))
def shortWeightedSymbol (K:Circle→ℂ)(ξ:Plane)(p:ℤ×ℝ):ℝ≥0∞:=
  (radialEnergyWeight p.2)^(1/2:ℝ)*ENNReal.ofReal ‖circularSymbol K (((2:ℝ)^p.1)*p.2) ξ‖
lemma shortWeightedSymbol_measurable {K:Circle→ℂ}(hmK:Measurable K)(ξ:Plane):
    Measurable (shortWeightedSymbol K ξ):=by
  have h1:Measurable (fun j:ℤ=>(2:ℝ)^j):=measurable_of_countable _
  let b:ℝ×Plane→ℂ:=fun p=>circularSymbol K p.1 p.2
  let c:ℤ×ℝ→ℝ×Plane:=fun p=>(((2:ℝ)^p.1)*p.2,ξ)
  have hb:Measurable b:=circularSymbol_joint_measurable hmK
  have hc:Measurable c:=((h1.comp measurable_fst).mul measurable_snd).prodMk measurable_const
  have hB:Measurable (b∘c):=hb.comp hc
  have hW:Measurable (fun p:ℤ×ℝ=>(radialEnergyWeight p.2)^(1/2:ℝ)):=
    (radialEnergyWeight_measurable.comp measurable_snd).pow_const _
  have hF:Measurable (fun p:ℤ×ℝ=>(radialEnergyWeight p.2)^(1/2:ℝ)*ENNReal.ofReal ‖(b∘c) p‖):=
    hW.mul hB.norm.ennreal_ofReal
  simpa only [shortWeightedSymbol,b,c,Function.comp_def] using hF

lemma shortWeightedSymbol_square (K:Circle→ℂ)(ξ:Plane)(p:ℤ×ℝ):
    shortWeightedSymbol K ξ p^(2:ℝ)=
      radialEnergyWeight p.2*ENNReal.ofReal (‖circularSymbol K (((2:ℝ)^p.1)*p.2) ξ‖^2):=by
  unfold shortWeightedSymbol
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←ENNReal.rpow_mul,
      show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),Real.rpow_two]

lemma frequencyEnergyNorm_eq (S:Finset ℤ){K:Circle→ℂ}(hmK:Measurable K)(ξ:Plane):
    frequencyEnergyNorm S K ξ=
      (∫⁻p,shortWeightedSymbol K ξ p^(2:ℝ) ∂shortFrequencyMeasure S)^(1/2:ℝ):=by
  unfold frequencyEnergyNorm shortFrequencyMeasure
  congr 1
  rw [lintegral_prod _ ((shortWeightedSymbol_measurable hmK ξ).pow_const 2).aemeasurable]
  rw [lintegral_finset]
  simp_rw [shortWeightedSymbol_square]
  simp [frequencyCircularEnergy,radialSquare]

lemma circularSymbol_add {K L:Circle→ℂ}(hK:Integrable K circleProb)(hL:Integrable L circleProb)(r:ℝ)(ξ:Plane):
    circularSymbol (fun z=>K z+L z) r ξ=circularSymbol K r ξ+circularSymbol L r ξ:=by
  unfold circularSymbol shiftMultiplier
  simp_rw [add_mul]
  have hi (A:Circle→ℂ)(hA:Integrable A circleProb):
      Integrable (fun z=>A z*cexp (↑(-2*π*⟪circularShift r z,ξ⟫)*I)) circleProb:=by
    have h:Measurable (fun z:Circle=>cexp (↑(-2*π*⟪circularShift r z,ξ⟫)*I)):=by
      have hI:Measurable (fun z:Circle=>⟪circularShift r z,ξ⟫):=
        continuous_inner.measurable.comp ((circularShift_measurable r).prodMk measurable_const)
      exact continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hI)).mul_const I)
    simpa only [mul_comm] using hA.bdd_mul h.aestronglyMeasurable ⟨1,fun z=>by rw [Complex.norm_exp];simp⟩
  exact integral_add (hi K hK) (hi L hL)

/-- Actual finite frequency energy norm has the triangle inequality
with a single product measure on scales and radial parameter. -/
theorem frequencyEnergyNorm_add {K L:Circle→ℂ}(hmK:Measurable K)(hmL:Measurable L)
    (hK:Integrable K circleProb)(hL:Integrable L circleProb)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S (fun z=>K z+L z) ξ≤frequencyEnergyNorm S K ξ+frequencyEnergyNorm S L ξ:=by
  rw [frequencyEnergyNorm_eq S (hmK.add hmL),frequencyEnergyNorm_eq S hmK,frequencyEnergyNorm_eq S hmL]
  let μ:=shortFrequencyMeasure S
  let A:=shortWeightedSymbol K ξ
  let B:=shortWeightedSymbol L ξ
  have hP:∀p:ℤ×ℝ,shortWeightedSymbol (fun z=>K z+L z) ξ p≤A p+B p:=by
    intro p
    simp only [A,B,shortWeightedSymbol]
    rw [circularSymbol_add hK hL,←mul_add]
    apply mul_le_mul_left'
    exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun p=>ENNReal.rpow_le_rpow (hP p) (by norm_num:0≤(2:ℝ))) (by norm_num:0≤(1/2:ℝ))).trans ?_
  exact ENNReal.lintegral_Lp_add_le (μ:=μ) (shortWeightedSymbol_measurable hmK ξ).aemeasurable
    (shortWeightedSymbol_measurable hmL ξ).aemeasurable (by norm_num:1≤(2:ℝ))
end
end R324
