import R324.ActualDirectionalMaxLp
import R324.ActualMassHolder
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {I:Type*}[Fintype I]
def angularAbsMeasure (K:Circle→ℂ):Measure Circle:=circleProb.withDensity (fun z=>ENNReal.ofReal ‖K z‖)
def angularMass (K:Circle→ℂ):ℝ≥0∞:=∫⁻z,ENNReal.ofReal ‖K z‖ ∂circleProb
lemma angularMass_ne_top {K:Circle→ℂ}(hK:Integrable K circleProb):angularMass K≠⊤:=by
  unfold angularMass
  exact ((hasFiniteIntegral_iff_norm K).mp hK.hasFiniteIntegral).ne
lemma angularAbsMeasure_mass {K:Circle→ℂ}(hmK:Measurable K):angularAbsMeasure K univ=angularMass K:=by
  unfold angularAbsMeasure angularMass
  calc
    _=∫⁻_z:Circle,(1:ℝ≥0∞) ∂circleProb.withDensity (fun z=>ENNReal.ofReal ‖K z‖):=by simp
    _=_:=by rw [lintegral_withDensity_eq_lintegral_mul circleProb hmK.norm.ennreal_ofReal measurable_const];simp
lemma angularAbsMeasure_finite {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):IsFiniteMeasure (angularAbsMeasure K):=by
  constructor
  rw [angularAbsMeasure_mass hmK]
  exact lt_top_iff_ne_top.mpr (angularMass_ne_top hK)
def angularDirectionalMax (K:Circle→ℂ)(r:I→ℝ)(h:Plane→ℝ)(x:Plane):ℝ≥0∞:=
  ∫⁻z,directionalPositiveMax r h z x ∂angularAbsMeasure K
lemma angularDirectionalMax_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ){h:Plane→ℝ}(hm:Measurable h):Measurable (angularDirectionalMax K r h):=by
  letI:=angularAbsMeasure_finite hmK hK
  exact (directionalPositiveMax_measurable r hm).lintegral_prod_left'
theorem actual_angular_directional_max_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i){h:Plane→ℝ}(hm:Measurable h)(hi:Integrable h volume)
    (hn:∀x,0≤h x){M p:ℝ}(hB:∀x,h x≤M)(hp:1<p):
    (∫⁻x,(angularDirectionalMax K r h x)^p)≤
      (angularMass K)^p*(6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p)):=by
  let ν:=angularAbsMeasure K
  letI:IsFiniteMeasure ν:=angularAbsMeasure_finite hmK hK
  let D:=fun zx:Circle×Plane=>directionalPositiveMax r h zx.1 zx.2
  have hmD:Measurable D:=directionalPositiveMax_measurable r hm
  have hPt:∀x,(angularDirectionalMax K r h x)^p≤(angularMass K)^(p-1)*
      (∫⁻z,(D (z,x))^p ∂ν):=by
    intro x
    exact (lintegral_power_le_mass ν (fun z=>D (z,x)) (hmD.comp (measurable_id.prodMk measurable_const)) hp).trans_eq
      (by rw [show ν univ=angularMass K from angularAbsMeasure_mass hmK])
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ ((hmD.pow_const p).lintegral_prod_left'),
    ←lintegral_prod_symm _ (hmD.pow_const p).aemeasurable,lintegral_prod _ (hmD.pow_const p).aemeasurable]
  have hBd:∀z:Circle,(∫⁻x,(D (z,x))^p)≤(6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p)):=
    fun z=>actual_directional_max_Lp r hr hm hi hn hB hp z
  refine (mul_le_mul_left' (lintegral_mono hBd) _).trans_eq ?_
  rw [lintegral_const,show ν univ=angularMass K from angularAbsMeasure_mass hmK]
  -- use a single power rewrite rather than changing every occurrence of W
  have he:(angularMass K)^(p-1)*angularMass K=(angularMass K)^p:=by
    calc
      _=(angularMass K)^(p-1)*(angularMass K)^(1:ℝ):=by rw [ENNReal.rpow_one]
      _=(angularMass K)^(p-1+1):=(ENNReal.rpow_add_of_nonneg (x:=angularMass K) (p-1) 1 (by linarith) (by norm_num)).symm
      _=_:=by congr 1;ring
  calc
    _=((angularMass K)^(p-1)*angularMass K)*((6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p))):=by ring
    _=_:=by rw [he];ring
end
end R324
