import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Group.AddCircle

namespace Directional
open Set MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] Real.fact_zero_lt_one
abbrev Phase := AddCircle (1:ℝ)
local instance : IsProbabilityMeasure (volume : Measure Phase) :=
  ⟨by simp⟩

def phaseArc (a b:ℝ):Set Phase := ((↑):ℝ→Phase) '' Ioo a b

theorem phaseArc_open (a b:ℝ):IsOpen (phaseArc a b) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

lemma phase_coe_inj_Ioc {s t:ℝ} (hs:s∈Ioc (0:ℝ) 1) (ht:t∈Ioc (0:ℝ) 1)
    (he:(s:Phase)=(t:Phase)):s=t:=by
  have H:= (AddCircle.equivIoc (1:ℝ) 0).symm.injective
    (show (AddCircle.equivIoc (1:ℝ) 0).symm ⟨s,by simpa using hs⟩ =
      (AddCircle.equivIoc (1:ℝ) 0).symm ⟨t,by simpa using ht⟩ from he)
  exact congrArg Subtype.val H

theorem phaseArc_mass {a b:ℝ} (ha:0≤a) (hb:b≤1):
    volume (phaseArc a b)=ENNReal.ofReal (b-a):=by
  rw [AddCircle.add_projection_respects_measure (T:=(1:ℝ)) 0 (phaseArc_open a b).measurableSet]
  have hE:QuotientAddGroup.mk ⁻¹' phaseArc a b ∩ Ioc (0:ℝ) (0+1)=Ioo a b:=by
    ext t
    constructor
    · rintro ⟨⟨s,hs,he⟩,ht⟩
      have hsI:s∈Ioc (0:ℝ) 1:=⟨ha.trans_lt hs.1,hs.2.le.trans hb⟩
      have htI:t∈Ioc (0:ℝ) 1:=by simpa using ht
      have hst:=phase_coe_inj_Ioc hsI htI he
      simpa [←hst] using hs
    · intro ht
      exact ⟨⟨t,ht,rfl⟩,⟨ha.trans_lt ht.1,by simpa using ht.2.le.trans hb⟩⟩
  rw [hE,Real.volume_Ioo]

def edgeArc (e x:ℝ) (i:Bool):Set Phase :=
  if i then {u | u-(x:Phase)∈phaseArc (1/2+e) (1-e)}
  else phaseArc e (1/2-e)

lemma edgeArc_open (e x:ℝ) (i:Bool):IsOpen (edgeArc e x i):=by
  cases i
  · exact phaseArc_open _ _
  · change IsOpen ((fun u:Phase=>u-(x:Phase)) ⁻¹' phaseArc (1/2+e) (1-e))
    exact (phaseArc_open _ _).preimage (continuous_id.sub continuous_const)

lemma edgeArc_mass {e x:ℝ} (he:0≤e) (he1:e<1/4) (i:Bool):
    volume (edgeArc e x i)=ENNReal.ofReal (1/2-2*e):=by
  cases i
  · change volume (phaseArc e (1/2-e))=_
    rw [phaseArc_mass he (by linarith)]
    congr 1;ring
  · change volume ((fun u:Phase=>u-(x:Phase)) ⁻¹' phaseArc (1/2+e) (1-e))=_
    have hmp:MeasurePreserving (fun u:Phase=>u-(x:Phase)) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Phase) (-(x:Phase))
    rw [hmp.measure_preimage (phaseArc_open _ _).measurableSet.nullMeasurableSet,
      phaseArc_mass (by linarith) (by linarith)]
    congr 1;ring

lemma phase_sub_coe (s t:ℝ): ((s:Phase)-(t:Phase))=((s-t:ℝ):Phase):=by
  rw [AddCircle.coe_sub]

theorem exact_arc_intersection {x:ℝ} (hx:0<x) (hx1:x<1/2):
    edgeArc 0 x false ∩ edgeArc 0 x true=phaseArc 0 x:=by
  ext u
  constructor
  · rintro ⟨h0,h1⟩
    change u∈phaseArc 0 (1/2-0) at h0
    change u-(x:Phase)∈phaseArc (1/2+0) (1-0) at h1
    simp only [sub_zero,add_zero] at h0 h1
    obtain ⟨t,ht,rfl⟩:=h0
    obtain ⟨s,hs,he⟩:=h1
    have htx:t<x:=by
      by_contra! H
      by_cases H':t=x
      · rw [H',sub_self] at he
        have H1:((1:ℝ):Phase)=(0:Phase):=AddCircle.coe_period (1:ℝ)
        have hst:=phase_coe_inj_Ioc
          (show s∈Ioc (0:ℝ) 1 from ⟨by linarith [hs.1],hs.2.le⟩)
          (show (1:ℝ)∈Ioc (0:ℝ) 1 by norm_num) (he.trans H1.symm)
        linarith [hs.2]
      · have ht1:s∈Ioc (0:ℝ) 1:=⟨by linarith [hs.1],hs.2.le⟩
        have ht2:t-x∈Ioc (0:ℝ) 1:=⟨sub_pos.mpr (lt_of_le_of_ne H (Ne.symm H')),
          by linarith [ht.2]⟩
        rw [phase_sub_coe] at he
        have hst:=phase_coe_inj_Ioc ht1 ht2 he
        linarith [hs.1,ht.2]
    exact ⟨t,⟨ht.1,htx⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨?_,?_⟩
    · exact ⟨t,⟨ht.1,by simpa using ht.2.trans hx1⟩,rfl⟩
    · change (t:Phase)-(x:Phase)∈phaseArc (1/2+0) (1-0)
      refine ⟨t-x+1,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
      rw [phase_sub_coe]
      exact AddCircle.coe_add_period (1:ℝ) (t-x)

def edgeOverlap (e x:ℝ):ℝ :=
  (volume (edgeArc e x false ∩ edgeArc e x true)).toReal

theorem edgeOverlap_zero {x:ℝ} (hx:0<x) (hx1:x<1/2):
    edgeOverlap 0 x=x:=by
  unfold edgeOverlap
  rw [exact_arc_intersection hx hx1,phaseArc_mass (by norm_num) (by linarith),sub_zero,ENNReal.toReal_ofReal hx.le]

lemma edgeArc_subset_zero {e:ℝ} (he:0≤e) (x:ℝ) (i:Bool):
    edgeArc e x i⊆edgeArc 0 x i:=by
  cases i
  · apply image_mono
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro u hu
    change u-(x:Phase)∈phaseArc (1/2+e) (1-e) at hu
    change u-(x:Phase)∈phaseArc (1/2+0) (1-0)
    exact image_mono (show Ioo (1/2+e) (1-e)⊆Ioo (1/2+0) (1-0) from
      fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩) hu

theorem edgeOverlap_bound {e x:ℝ} (he:0≤e) (hx:0<x) (hx1:x<1/2):
    0≤edgeOverlap e x ∧ edgeOverlap e x≤x:=by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (inter_subset_inter
    (edgeArc_subset_zero he x false) (edgeArc_subset_zero he x true)))).trans_eq (edgeOverlap_zero hx hx1)
end
end Directional
