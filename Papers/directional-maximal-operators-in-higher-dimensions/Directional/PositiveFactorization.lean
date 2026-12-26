import Directional.DyadicProbability
namespace Directional
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

variable {X:Type*}[MeasurableSpace X]

lemma measurableHolder_product (μ:Measure X){f g:X → ℝ≥0∞}(hf:Measurable f)(hg:Measurable g)
    {a b:ℝ}(ha:0 < a)(hb:0 < b)(hab:a+b=1):
    (∫⁻x,(f x)^a*(g x)^b ∂μ) ≤ (∫⁻x,f x ∂μ)^a*(∫⁻x,g x ∂μ)^b:=by
  have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.holderConjugate_one_div ha hb hab)
    (hf.pow_const a).aemeasurable (hg.pow_const b).aemeasurable
  simp only [Pi.mul_apply] at h
  simp_rw [←ENNReal.rpow_mul,show a*(1/a)=1 by field_simp [ha.ne'],
    show b*(1/b)=1 by field_simp [hb.ne'],ENNReal.rpow_one] at h
  have he:1/(1/a)=a:=by field_simp [ha.ne']
  have he':1/(1/b)=b:=by field_simp [hb.ne']
  rw [he,he'] at h
  exact h

def PositiveMultiplicative (T:(X → ℝ≥0∞) → X → ℝ≥0∞):Prop:=
  ∀{f g:X → ℝ≥0∞},Measurable f → Measurable g → ∀{a b:ℝ},0 < a → 0 < b → a+b=1 → 
    ∀x,T (fun x=> (f x)^a*(g x)^b) x ≤ (T f x)^a*(T g x)^b

def PositiveMeasurable (T:(X → ℝ≥0∞) → X → ℝ≥0∞):Prop:=
  ∀{f:X → ℝ≥0∞},Measurable f → Measurable (T f)
def PositiveMonotone (T:(X → ℝ≥0∞) → X → ℝ≥0∞):Prop:=
  ∀{f g:X → ℝ≥0∞},f ≤ g → T f ≤ T g

theorem PositiveMultiplicative.compose {T U:(X → ℝ≥0∞) → X → ℝ≥0∞}
    (hT:PositiveMultiplicative T)(hU:PositiveMultiplicative U)(hmU:PositiveMeasurable U)
    (hmon:PositiveMonotone T):PositiveMultiplicative (T∘U):=by
  intro f g hf hg a b ha hb hab x
  exact (hmon (hU hf hg ha hb hab) x).trans (hT (hmU hf) (hmU hg) ha hb hab x)

lemma two_term_holder (u v s t:ℝ≥0∞){a b:ℝ}(ha:0 < a)(hb:0 < b)(hab:a+b=1):
    u^a*s^b+v^a*t^b ≤ (u+v)^a*(s+t)^b:=by
  letI:MeasurableSpace Bool:=⊤
  letI:MeasurableSingletonClass Bool:=⟨fun _=> by trivial⟩
  let f:Bool → ℝ≥0∞:=fun k=> if k then u else v
  let g:Bool → ℝ≥0∞:=fun k=> if k then s else t
  have h:=measurableHolder_product (Measure.count:Measure Bool) (measurable_of_countable f) (measurable_of_countable g) ha hb hab
  simpa only [lintegral_count,tsum_fintype,Fintype.sum_bool,f,g,if_true,Bool.false_eq_true,if_false] using h

theorem PositiveMultiplicative.add {T U:(X → ℝ≥0∞) → X → ℝ≥0∞}
    (hT:PositiveMultiplicative T)(hU:PositiveMultiplicative U):
    PositiveMultiplicative (fun f x=> T f x+U f x):=by
  intro f g hf hg a b ha hb hab x
  exact (add_le_add (hT hf hg ha hb hab x) (hU hf hg ha hb hab x)).trans (two_term_holder _ _ _ _ ha hb hab)

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

lemma lineAverage_multiplicative (u:V)(r:PosRadius){f g:V → ℝ≥0∞}(hf:Measurable f)(hg:Measurable g)
    {a b:ℝ}(ha:0 < a)(hb:0 < b)(hab:a+b=1)(x:V):
    lineAverage (fun y=> (f y)^a*(g y)^b) x u r.val ≤ 
      (lineAverage f x u r.val)^a*(lineAverage g x u r.val)^b:=by
  simp_rw [←boxProbability_axisConv]
  unfold positiveAxisConv
  exact measurableHolder_product (boxProbability r) (hf.comp (measurable_const.add (measurable_id.smul_const u)))
    (hg.comp (measurable_const.add (measurable_id.smul_const u))) ha hb hab

theorem lineMax_multiplicative (S:Set V):PositiveMultiplicative (lineMax S):=by
  intro f g hf hg a b ha hb hab x
  unfold lineMax
  apply iSup_le
  intro u
  apply iSup_le
  intro r
  refine (lineAverage_multiplicative u.val r hf hg ha hb hab x).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (lineAverage_le _ f x u.property r.property) ha.le)
    (ENNReal.rpow_le_rpow (lineAverage_le _ g x u.property r.property) hb.le)

lemma lineMax_monotone_data (S:Set V):PositiveMonotone (lineMax S):=by
  intro f g h x
  unfold lineMax
  refine iSup_le (fun u=> iSup_le fun r=> ?_ )
  have hR:lineAverage f x u.val r.val ≤ lineAverage g x u.val r.val:=by
    unfold lineAverage
    exact mul_le_mul_left' (lintegral_mono fun y=> h _) _
  exact hR.trans (lineAverage_le S g x u.property r.property)

lemma lineMax_measurable_data {S:Set V}(hS:S.Countable):PositiveMeasurable (lineMax S):=
  fun h=> actual_lineMax_countable_measurable S hS h

end
end Directional
