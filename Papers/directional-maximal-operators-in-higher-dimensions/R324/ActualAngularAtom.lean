import R324.ActualAnnularAtomCost
import R324.ActualCircularEnergyBudget
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def angularAtom (K:Circle→ℂ)(E:Set Circle):Circle→ℂ:=
  fun z=>E.indicator K z-∫w,E.indicator K w ∂circleProb

def angularAtomMass (K:Circle→ℂ)(E:Set Circle):ℝ:=
  ∫z,‖E.indicator K z‖ ∂circleProb

lemma angularAtom_measurable {K:Circle→ℂ}{E:Set Circle}(hmK:Measurable K)(hmE:MeasurableSet E):
    Measurable (angularAtom K E):=(hmK.indicator hmE).sub measurable_const
lemma angularAtom_integrable {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E):
    Integrable (angularAtom K E) circleProb:=(hK.indicator hmE).sub (integrable_const _)
lemma angularAtom_zero {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E):
    (∫z,angularAtom K E z ∂circleProb)=0:=by
  unfold angularAtom
  rw [integral_sub (hK.indicator hmE) (integrable_const _)]
  simp
lemma angularAtom_mass_nonneg (K:Circle→ℂ)(E:Set Circle):0≤angularAtomMass K E:=
  integral_nonneg fun _=>norm_nonneg _
lemma angularAtom_L1 {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E):
    annularL1 (angularAtom K E)≤ENNReal.ofReal (2*angularAtomMass K E):=by
  unfold annularL1
  apply ENNReal.ofReal_le_ofReal
  have hM:‖∫w,E.indicator K w ∂circleProb‖≤angularAtomMass K E:=norm_integral_le_integral_norm _
  have hP:∀z,‖angularAtom K E z‖≤‖E.indicator K z‖+angularAtomMass K E:=
    fun z=>(norm_sub_le _ _).trans (add_le_add_left hM _)
  refine (integral_mono (angularAtom_integrable hK hmE).norm ((hK.indicator hmE).norm.add (integrable_const _)) hP).trans_eq ?_
  change (∫x,‖E.indicator K x‖+angularAtomMass K E ∂circleProb)=_
  rw [integral_add (hK.indicator hmE).norm (integrable_const _)]
  simp [angularAtomMass,two_mul]

lemma indicator_angular_sq_integral_le {K:Circle→ℂ}{E:Set Circle}(hmE:MeasurableSet E)
    {M:ℝ}(hM:0 ≤ M)(hBand:∀z∈E,‖K z‖≤M):
    (∫⁻z,ENNReal.ofReal (‖E.indicator K z‖^2) ∂circleProb)≤ENNReal.ofReal (M^2)*circleProb E:=by
  have hP:∀z,ENNReal.ofReal (‖E.indicator K z‖^2)≤E.indicator (fun _=>ENNReal.ofReal (M^2)) z:=by
    intro z
    by_cases hz:z∈E
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hBand z hz) 2)
    · rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,norm_zero]
      simp
  exact (lintegral_mono hP).trans_eq (by rw [lintegral_indicator hmE];simp)

lemma angularAtom_mass_upper {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)
    {M:ℝ}(hM:0 ≤ M)(hBand:∀z∈E,‖K z‖≤M):
    ENNReal.ofReal (angularAtomMass K E)≤ENNReal.ofReal M*circleProb E:=by
  unfold angularAtomMass
  rw [ofReal_integral_eq_lintegral_ofReal (hK.indicator hmE).norm (Eventually.of_forall fun _=>norm_nonneg _)]
  have hP:∀z,ENNReal.ofReal ‖E.indicator K z‖≤E.indicator (fun _=>ENNReal.ofReal M) z:=by
    intro z
    by_cases hz:z∈E
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal (hBand z hz)
    · rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,norm_zero,ENNReal.ofReal_zero]
  exact (lintegral_mono hP).trans_eq (by rw [lintegral_indicator hmE];simp)

lemma angularAtom_mass_lower {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)
    {m:ℝ}(hm:0 ≤ m)(hBand:∀z∈E, m ≤ ‖K z‖):
    ENNReal.ofReal m*circleProb E≤ENNReal.ofReal (angularAtomMass K E):=by
  unfold angularAtomMass
  rw [ofReal_integral_eq_lintegral_ofReal (hK.indicator hmE).norm (Eventually.of_forall fun _=>norm_nonneg _)]
  have hP:∀z,E.indicator (fun _=>ENNReal.ofReal m) z≤ENNReal.ofReal ‖E.indicator K z‖:=by
    intro z
    by_cases hz:z∈E
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal (hBand z hz)
    · rw [Set.indicator_of_not_mem hz]
      exact bot_le
  refine le_trans ?_ (lintegral_mono hP)
  rw [lintegral_indicator hmE]
  simp

/-- The genuine centered atom squared mass is bounded by four times its
uncentered amplitude-square times the actual Haar measure. -/
theorem angularAtom_square {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)
    {M:ℝ}(hM:0 ≤ M)(hBand:∀z∈E,‖K z‖≤M):
    (∫⁻z,ENNReal.ofReal (‖angularAtom K E z‖^2) ∂circleProb)≤4*ENNReal.ofReal (M^2)*circleProb E:=by
  let a:=angularAtomMass K E
  have ha:0≤a:=angularAtom_mass_nonneg _ _
  have hMean:‖∫w,E.indicator K w ∂circleProb‖≤a:=norm_integral_le_integral_norm _
  have hPoint:∀z,ENNReal.ofReal (‖angularAtom K E z‖^2)≤
      2*(ENNReal.ofReal (‖E.indicator K z‖^2))+ENNReal.ofReal (2*a^2):=by
    intro z
    have hN:‖angularAtom K E z‖≤‖E.indicator K z‖+a:= (norm_sub_le _ _).trans (add_le_add_left hMean _)
    have hS:‖angularAtom K E z‖^2≤2*‖E.indicator K z‖^2+2*a^2:=
      (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans (by nlinarith [sq_nonneg (‖E.indicator K z‖-a)])
    refine (ENNReal.ofReal_le_ofReal hS).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
  refine (lintegral_mono hPoint).trans ?_
  -- Only an a.e.-measurable first summand is needed.
  have hAe:AEMeasurable (fun z=>2*ENNReal.ofReal (‖E.indicator K z‖^2)) circleProb:=
    aemeasurable_const.mul ((hK.indicator hmE).aestronglyMeasurable.norm.aemeasurable.pow_const 2 |>.ennreal_ofReal)
  rw [lintegral_add_left' hAe,lintegral_const_mul'' _ ((hK.indicator hmE).aestronglyMeasurable.norm.aemeasurable.pow_const 2 |>.ennreal_ofReal)]
  simp only [lintegral_const,measure_univ,mul_one]
  have hA:=angularAtom_mass_upper hK hmE hM hBand
  have hA2:ENNReal.ofReal (2*a^2)≤2*ENNReal.ofReal (M^2)*circleProb E:=by
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow ha,ENNReal.ofReal_pow hM]
    have hP:circleProb E≤1:=by simpa using (measure_mono (Set.subset_univ E):circleProb E≤circleProb univ)
    have hh:=pow_le_pow_left' hA 2
    rw [mul_pow] at hh
    calc
      _≤2*((ENNReal.ofReal M)^2*(circleProb E)^2):=mul_le_mul_left' hh _
      _≤_:=by
        rw [←mul_assoc,pow_two (circleProb E)]
        exact mul_le_mul_left' (mul_le_of_le_one_right' hP) _
  refine (add_le_add (mul_le_mul_left' (indicator_angular_sq_integral_le hmE hM hBand) _) hA2).trans_eq ?_
  rw [←mul_assoc,←add_mul,←add_mul]
  norm_num
end
end R324
