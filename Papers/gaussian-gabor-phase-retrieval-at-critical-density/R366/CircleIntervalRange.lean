import R366.TorusCoordinates
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance] Real.fact_zero_lt_one
local instance circleIntervalRangeMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance circleIntervalRangeHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance circleIntervalRangeProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def intRep (a:ℝ)(u:UnitAddCircle):ℝ:=AddCircle.equivIoc 1 a u
lemma intRep_mem (a:ℝ)(u:UnitAddCircle):intRep a u∈Ioc a (a+1):=(AddCircle.equivIoc 1 a u).property
lemma intRep_measurable (a:ℝ):Measurable (intRep a):=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 a).measurable
lemma intRep_coe (a:ℝ)(u:UnitAddCircle):(intRep a u:UnitAddCircle)=u :=
  (AddCircle.equivIoc 1 a).symm_apply_apply u
lemma intRep_ofReal {a x:ℝ}(hx:x∈Ioc a (a+1)):intRep a (x:UnitAddCircle)=x :=
  congrArg Subtype.val ((AddCircle.equivIoc 1 a).apply_symm_apply ⟨x,hx⟩)

/-- Actual representative map is measure-preserving onto each real fundamental interval. -/
theorem intRep_measurePreserving (a:ℝ):
    MeasurePreserving (intRep a) torusHaar (volume.restrict (Ioc a (a+1))) := by
  refine ⟨intRep_measurable a,?_⟩
  apply Measure.ext
  intro s hs
  have H:=UnitAddCircle.measurePreserving_mk a
  have hpre:MeasurableSet (intRep a ⁻¹' s):=(intRep_measurable a) hs
  rw [Measure.map_apply (intRep_measurable a) hs,torusHaar_eq_standard,←H.map_eq,Measure.map_apply H.measurable hpre]
  rw [Measure.restrict_apply (H.measurable hpre),Measure.restrict_apply hs]
  congr 1
  ext x
  constructor
  · rintro ⟨hx,hI⟩
    exact ⟨by simpa only [mem_preimage,intRep_ofReal hI] using hx,hI⟩
  · rintro ⟨hx,hI⟩
    exact ⟨by simpa only [mem_preimage,intRep_ofReal hI] using hx,hI⟩

theorem interval_mk_measurePreserving (a:ℝ):
    MeasurePreserving ((↑):ℝ→UnitAddCircle) (volume.restrict (Ioc a (a+1))) torusHaar := by
  rw [torusHaar_eq_standard]
  exact UnitAddCircle.measurePreserving_mk a

lemma intRep_integral {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a:ℝ)(f:ℝ→E): (∫ u:UnitAddCircle,f (intRep a u) ∂torusHaar)=∫ x in Ioc a (a+1),f x := by
  have H:=AddCircle.integral_preimage (1:ℝ) a (fun u=>f (intRep a u))
  change (∫ x:ℝ in Ioc a (a+1),f (intRep a (x:UnitAddCircle))) =
    ∫ u:UnitAddCircle,f (intRep a u) ∂(AddCircle.measureSpace (1:ℝ)).volume at H
  rw [←torusHaar_eq_standard] at H
  rw [←H]
  exact setIntegral_congr_fun measurableSet_Ioc (fun x hx=>by rw [intRep_ofReal hx])

end
end R366
