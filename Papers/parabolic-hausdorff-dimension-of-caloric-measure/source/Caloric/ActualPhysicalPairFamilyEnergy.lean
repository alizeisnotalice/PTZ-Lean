import Caloric.ActualPairFamilyTimeScale

/-! The physical density read back from the actual normalized
family contact. Both sides have exactly the same d exponent.
After cancellation the literal Lemma6 coefficient is unchanged
at every physical sibling scale. Source-only pending exact
physical output matching and next serial verification. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 950000
variable {W:Type*}[MeasurableSpace W]

def physicalPairFamilyDensity (d:ℝ≥0)(side:Bool)
    (f g:W×ℝ→ℝ≥0∞):W×PairOutput→ℝ≥0∞:=
  actualFamilyPairTimeNormalize d⁻¹
    (pairFamilySplitDensity side (actualFamilyTimeNormalize d f) (actualFamilyTimeNormalize d g))

theorem physicalPairFamilyDensity_measurable (d:ℝ≥0)(side:Bool)
    {f g:W×ℝ→ℝ≥0∞}(hf:Measurable f)(hg:Measurable g):
    Measurable (physicalPairFamilyDensity d side f g):=
  actualFamilyPairTimeNormalize_measurable _ (pairFamilySplitDensity_measurable side
    (actualFamilyTimeNormalize_measurable d hf) (actualFamilyTimeNormalize_measurable d hg))

theorem actual_physical_pair_family_energy (μ:Measure W){d:ℝ≥0}(hd:0<d){θ:ℝ}
    (hθ0:0<θ)(hθ1:θ≤1/4){f g:W×ℝ→ℝ≥0∞}(hf:Measurable f)(hg:Measurable g):
    (∫⁻v,(physicalPairFamilyDensity d false f g v)^(1+θ)+
      (physicalPairFamilyDensity d true f g v)^(1+θ)∂μ.prod pairOutputReference)≤
        ENNReal.ofReal (1-literalPairGain θ*θ/27)*
          (∫⁻v,(f v+g v)^(1+θ)∂μ.prod (volume:Measure ℝ)):=by
  let q:ℝ:=1+θ
  have hq:1≤q:=by unfold q;linarith
  let F:=actualFamilyTimeNormalize d f
  let G:=actualFamilyTimeNormalize d g
  have hF:Measurable F:=actualFamilyTimeNormalize_measurable d hf
  have hG:Measurable G:=actualFamilyTimeNormalize_measurable d hg
  let T(i:Bool):=pairFamilySplitDensity i F G
  have hT(i:Bool):Measurable (T i):=pairFamilySplitDensity_measurable i hF hG
  let e:ℝ≥0∞:=(↑(d⁻¹:ℝ≥0):ℝ≥0∞)^(q-1)
  let c:ℝ≥0∞:=ENNReal.ofReal (1-literalPairGain θ*θ/27)
  let A:ℝ≥0∞:=∫⁻v,(f v+g v)^q∂μ.prod (volume:Measure ℝ)
  let V:=μ.prod pairOutputReference
  have he(i:Bool):
      (∫⁻v,(physicalPairFamilyDensity d i f g v)^q∂V)=
        e*∫⁻v,(T i v)^q∂V:=
    actualFamilyPairTimeNormalize_energy μ (inv_pos.2 hd) (hT i) hq
  have hIn:(∫⁻v,(F v+G v)^q∂μ.prod (volume:Measure ℝ))=(d:ℝ≥0∞)^(q-1)*A:=by
    change (∫⁻v,(F+G) v^q∂μ.prod (volume:Measure ℝ))=_
    rw [←actualFamilyTimeNormalize_add d f g]
    exact actualFamilyTimeNormalize_energy μ hd (hf.add hg) hq
  have hB:(∫⁻v,(T false v)^q+(T true v)^q∂V)≤c*((d:ℝ≥0∞)^(q-1)*A):=by
    rw [←hIn]
    exact actual_pair_family_split_energy μ hθ0 hθ1 hF hG
  have hCancel:e*(d:ℝ≥0∞)^(q-1)=1:=by
    have hD:(d:ℝ≥0∞)≠0:=by exact_mod_cast hd.ne'
    unfold e
    rw [ENNReal.coe_inv hd.ne',ENNReal.inv_rpow,←ENNReal.rpow_neg,←ENNReal.rpow_add _ _ hD ENNReal.coe_ne_top]
    simp
  change (∫⁻v,(physicalPairFamilyDensity d false f g v)^q+(
    physicalPairFamilyDensity d true f g v)^q∂V)≤c*A
  rw [lintegral_add_left ((physicalPairFamilyDensity_measurable d false hf hg).pow_const q),
    he false,he true,←mul_add,←lintegral_add_left ((hT false).pow_const q)]
  apply (mul_le_mul_right hB e).trans_eq
  calc
    e*(c*((d:ℝ≥0∞)^(q-1)*A))=c*(e*(d:ℝ≥0∞)^(q-1))*A:=by ac_rfl
    _=c*A:=by rw [hCancel,mul_one]

end Caloric.Actual
