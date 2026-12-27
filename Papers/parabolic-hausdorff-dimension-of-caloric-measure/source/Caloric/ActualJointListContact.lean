import Caloric.ActualJointClockAge
import Caloric.ActualJointExit
import Caloric.ActualRenewalContactPast

/-! Genuine finite-list first chronological contact jointly Borel in
all physical clock environments, starting state and continuous Wiener
path, using a closed event projected along a compact time interval.
The domain is the actual open complement of the Cantor set at times
where every listed clock is closed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

variable {N:ℕ} {W:Type*}[MeasurableSpace W][TopologicalSpace W][BorelSpace W]

def actualListDomain (C:Set (Spatial 1))(len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(w:W):Set (SpaceTime 1) :=
  {z|z.1∉C∨timeValue z.2∈listWindowOpen len (u w)}

lemma actualListDomain_open {C:Set (Spatial 1)}(hC:IsClosed C)
    (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(w:W):
    IsOpen (actualListDomain C len u w):=
  (hC.isOpen_compl.preimage continuous_fst).union
    ((listWindowOpen_isOpen len (u w)).preimage (continuous_timeValue.comp continuous_snd))

theorem actualListDomain_joint_open {C:Set (Spatial 1)}(hC:IsClosed C)
    (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)
    (hu:∀k i,Continuous (fun w=>u w k i)):
    IsOpen {wz:W×SpaceTime 1|wz.2∈actualListDomain C len u wz.1} := by
  have he:{wz:W×SpaceTime 1|wz.2∈actualListDomain C len u wz.1}=
    {wz:W×SpaceTime 1|wz.2.1∉C}∪
      ⋃k:Fin N,⋃i:ℤ,{wz:W×SpaceTime 1|u wz.1 k i<timeValue wz.2.2∧timeValue wz.2.2<u wz.1 k i+len k} := by
    ext wz;unfold actualListDomain listWindowOpen clockOpenWindows;simp
  rw [he]
  apply IsOpen.union (hC.isOpen_compl.preimage continuous_snd.fst)
  exact isOpen_iUnion fun k=>isOpen_iUnion fun i=>
    (isOpen_lt ((hu k i).comp continuous_fst) (continuous_timeValue.comp continuous_snd.snd)).inter
      (isOpen_lt (continuous_timeValue.comp continuous_snd.snd) (((hu k i).comp continuous_fst).add continuous_const))

abbrev ListPathSample:=SpaceTime 1×SpatialPath 1

def actualListExitTime (C:Set (Spatial 1))(len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)
    (w:W)(v:ListPathSample):ℝ≥0∞:=exitTime .forward (actualListDomain C len u w) v.1 v.2

lemma actual_list_exit_joint_closed_by {C:Set (Spatial 1)}(hC:IsClosed C)
    (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(hu:∀k i,Continuous (fun w=>u w k i))(R:ℝ≥0):
    IsClosed {w:W×ListPathSample|∃v≤R,v∈hitTimes .forward
      (actualListDomain C len u w.1) w.2.1 w.2.2} := by
  let I:=Icc (0:ℝ≥0) R
  letI:CompactSpace I:=isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
  let F (w:(W×ListPathSample)×I):W×SpaceTime 1:=
    (w.1.1,trajectory .forward w.1.2.1 w.1.2.2 w.2.val)
  have hF:Continuous F:=continuous_fst.fst.prodMk ((actual_trajectory_all_continuous .forward).comp
    (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd)))
  let A:=F⁻¹'{w:W×SpaceTime 1|w.2∈actualListDomain C len u w.1}ᶜ
  have hA:IsClosed A:=(actualListDomain_joint_open hC len u hu).isClosed_compl.preimage hF
  have he:{w:W×ListPathSample|∃v≤R,v∈hitTimes .forward
      (actualListDomain C len u w.1) w.2.1 w.2.2}=Prod.fst '' A := by
    ext w
    constructor
    · rintro ⟨v,hv,hout⟩
      exact ⟨(w,⟨v,zero_le,hv⟩),hout,rfl⟩
    · rintro ⟨⟨w',v⟩,hv,rfl⟩
      exact ⟨v.val,v.property.2,hv⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hA

theorem actualListExitTime_joint_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(hu:∀k i,Continuous (fun w=>u w k i)):
    Measurable (fun z:W×ListPathSample=>actualListExitTime C len u z.1 z.2) := by
  apply measurable_of_Iic
  intro R
  by_cases hR:R=⊤
  · rw [hR,Iic_top,preimage_univ];exact MeasurableSet.univ
  · have he:(fun z:W×ListPathSample=>actualListExitTime C len u z.1 z.2)⁻¹' Iic R=
        {z:W×ListPathSample|∃v≤R.toNNReal,v∈hitTimes .forward
          (actualListDomain C len u z.1) z.2.1 z.2.2} := by
      ext z
      change exitTime .forward (actualListDomain C len u z.1) z.2.1 z.2.2≤R↔_
      rw [←ENNReal.coe_toNNReal hR]
      exact exitTime_le_iff_hit (actualListDomain_open hC len u z.1) z.2.1 z.2.2 _
    rw [he]
    exact (actual_list_exit_joint_closed_by hC len u hu R.toNNReal).measurableSet

def actualListContactPoint (C:Set (Spatial 1))(len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)
    (w:W)(v:ListPathSample):SpaceTime 1:=
  exitPoint .forward (actualListDomain C len u w) v.1 v.2

theorem actualListContactPoint_joint_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(hu:∀k i,Continuous (fun w=>u w k i)):
    Measurable (fun z:W×ListPathSample=>actualListContactPoint C len u z.1 z.2) := by
  let T (z:W×ListPathSample):=actualListExitTime C len u z.1 z.2
  have hT:Measurable T:=actualListExitTime_joint_measurable hC len u hu
  let J (z:W×ListPathSample):= (z.2,(T z).toNNReal)
  have hJ:Measurable J:=measurable_snd.prodMk (ENNReal.measurable_toNNReal.comp hT)
  change Measurable ((fun z:ListPathSample×ℝ≥0=>trajectory .forward z.1.1 z.1.2 z.2) ∘ J)
  exact (actual_trajectory_all_continuous .forward).measurable.comp hJ

theorem actualListContactPoint_closed {C:Set (Spatial 1)}(hC:IsClosed C)
    (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(w:W)(v:ListPathSample)
    (h:actualListExitTime C len u w v≠⊤):
    (actualListContactPoint C len u w v).1∈C∧
      timeValue (actualListContactPoint C len u w v).2∉listWindowOpen len (u w) := by
  have hh:actualListContactPoint C len u w v∉actualListDomain C len u w:=
    (exitTime_isLeast (actualListDomain_open hC len u w) h).1
  change ¬((actualListContactPoint C len u w v).1∉C∨
    timeValue (actualListContactPoint C len u w v).2∈listWindowOpen len (u w)) at hh
  exact ⟨not_not.mp (not_or.mp hh).1,(not_or.mp hh).2⟩

end Caloric.Actual
