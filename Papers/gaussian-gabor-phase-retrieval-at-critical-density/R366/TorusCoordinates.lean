import R366.GaussianZakWeight
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology Interval ENNReal
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one

def torusHaar:Measure UnitAddCircle:=AddCircle.haarAddCircle
local instance : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
abbrev Torus2:=UnitAddTorus (Fin 2)
abbrev TorusL2:=Lp ℂ 2 (volume:Measure Torus2)

def centerRep (u:UnitAddCircle):ℝ := AddCircle.equivIoc 1 (-1/2) u
lemma centerRep_mem (u:UnitAddCircle):centerRep u∈Icc (-1/2) (1/2):=by
  have H: (AddCircle.equivIoc 1 (-1/2) u:ℝ)∈Ioc (-1/2) (-1/2+1):=(AddCircle.equivIoc 1 (-1/2) u).property
  change centerRep u ∈ Ioc (-1/2) (-1/2+1) at H
  exact ⟨H.1.le,by linarith [H.2]⟩
lemma centerRep_abs (u:UnitAddCircle):|centerRep u|≤1/2:=by
  have H:=centerRep_mem u
  exact abs_le.mpr ⟨by linarith [H.1],H.2⟩
lemma centerRep_coe (u:UnitAddCircle):(centerRep u:UnitAddCircle)=u :=
  (AddCircle.equivIoc 1 (-1/2)).symm_apply_apply u
lemma centerRep_measurable:Measurable centerRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 (-1/2)).measurable
lemma centerRep_zero:centerRep 0=0 := by
  have H: (0:ℝ)∈Ioc (-1/2) (-1/2+1):=by norm_num
  have h:= (AddCircle.equivIoc 1 (-1/2)).apply_symm_apply ⟨0,H⟩
  exact congrArg Subtype.val h

lemma centerRep_ofReal {x:ℝ} (hx:x∈Ioc (-1/2) (1/2)):centerRep (x:UnitAddCircle)=x := by
  have H:x∈Ioc (-1/2) (-1/2+1):=⟨hx.1,by linarith [hx.2]⟩
  exact congrArg Subtype.val ((AddCircle.equivIoc 1 (-1/2)).apply_symm_apply ⟨x,H⟩)

def torusRad (z:Torus2):ℝ := Real.sqrt ((centerRep (z 0))^2+(centerRep (z 1))^2)
lemma torusRad_nonneg (z:Torus2):0≤torusRad z:=Real.sqrt_nonneg _
lemma torusRad_sq (z:Torus2):torusRad z^2=(centerRep (z 0))^2+(centerRep (z 1))^2:=Real.sq_sqrt (by positivity)
lemma torusRad_measurable:Measurable torusRad:=by
  unfold torusRad
  exact Real.continuous_sqrt.measurable.comp
    (((centerRep_measurable.comp (measurable_pi_apply (0:Fin 2))).pow_const 2).add ((centerRep_measurable.comp (measurable_pi_apply (1:Fin 2))).pow_const 2))
lemma torusRad_eq_zero (z:Torus2):torusRad z=0 ↔ z=0 := by
  constructor
  · intro h
    have hs:=torusRad_sq z
    rw [h,zero_pow (by decide : 2≠0)] at hs
    have h1:centerRep (z 0)=0:=by nlinarith [sq_nonneg (centerRep (z 1))]
    have h2:centerRep (z 1)=0:=by nlinarith [sq_nonneg (centerRep (z 0))]
    funext i
    fin_cases i
    · change z 0=0
      rw [←centerRep_coe (z 0),h1];rfl
    · change z 1=0
      rw [←centerRep_coe (z 1),h2];rfl
  · rintro rfl;simp [torusRad,centerRep_zero]

lemma torusHaar_eq_standard:torusHaar=(AddCircle.measureSpace (1:ℝ)).volume := by
  symm
  change (AddCircle.measureSpace (1:ℝ)).volume = AddCircle.haarAddCircle
  rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]

/-- Centered interval realizes the normalized circle measure. -/
theorem centerRep_integral (f:ℝ→ℝ) :
    (∫ u:UnitAddCircle,f (centerRep u))=(∫ x in Ioc (-1/2) (1/2),f x) := by
  have H:=AddCircle.integral_preimage (1:ℝ) (-1/2) (fun u=>f (centerRep u))
  rw [show (-1/2:ℝ)+1=1/2 by norm_num] at H
  change (∫ x:ℝ in Ioc (-1/2) (1/2),f (centerRep (x:UnitAddCircle))) =
    ∫ u:UnitAddCircle,f (centerRep u) ∂(AddCircle.measureSpace (1:ℝ)).volume at H
  rw [←torusHaar_eq_standard] at H
  change (∫ u:UnitAddCircle,f (centerRep u) ∂torusHaar)=_
  rw [←H]
  exact setIntegral_congr_fun measurableSet_Ioc (fun x hx=>by rw [centerRep_ofReal hx])

lemma torusHaar_noAtoms:NoAtoms (volume:Measure UnitAddCircle) := by
  constructor
  intro u
  have H:=UnitAddCircle.measurePreserving_mk (-1/2)
  have hM:MeasurableSet ({u}:Set UnitAddCircle):=measurableSet_singleton _
  change torusHaar {u}=0
  rw [torusHaar_eq_standard,←H.map_eq,Measure.map_apply H.measurable hM,Measure.restrict_apply (H.measurable hM)]
  apply measure_mono_null _ (measure_singleton (centerRep u))
  rintro x ⟨hx,hI⟩
  have hi:x∈Ioc (-1/2) (1/2):=⟨hI.1,by linarith [hI.2]⟩
  have hEq:(x:UnitAddCircle)=u:=hx
  rw [←hEq,centerRep_ofReal hi]
  exact mem_singleton _

end
end R366
