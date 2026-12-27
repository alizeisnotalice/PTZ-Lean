import Caloric.ActualRenewalMixedStageBudget

/-! The actual original stage zero D0=C×R, with no clock
whatsoever. The entrance measure is arbitrary finite and
independent of later clocks. Its static spatial-C hit measure,
scalar report, and group restrictions are genuine finite laws.
The no-clock previous input kernel is constant on RenewalFamily
0, not an artificial older clock required to be closed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1050000

def actualStaticCarrierDomain (C:Set (Spatial 1)):Set (SpaceTime 1):=
  {z|z.1∉C}

theorem actualStaticCarrierDomain_open {C:Set (Spatial 1)}(hC:IsClosed C):
    IsOpen (actualStaticCarrierDomain C):=hC.isOpen_compl.preimage continuous_fst

theorem actualStaticCarrierDomain_compl_nonempty {C:Set (Spatial 1)}(hCn:C.Nonempty):
    (actualStaticCarrierDomain C)ᶜ.Nonempty:=by
  obtain ⟨x,hx⟩:=hCn
  exact ⟨(x,timeMake 0),by change ¬ x∉C;exact not_not_intro hx⟩

def actualStaticBaseHit {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1)):Measure (SpaceTime 1):=
  η.bind (actualPhysicalHitKernel (actualStaticCarrierDomain_open hC))

theorem actualStaticBaseHit_mass_le {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1)):
    actualStaticBaseHit hC η univ≤η univ:=by
  let K:=actualPhysicalHitKernel (actualStaticCarrierDomain_open hC)
  unfold actualStaticBaseHit
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.measurable K).aemeasurable]
  calc
    _≤∫⁻z,(1:ℝ≥0∞)∂η:=by
      apply lintegral_mono
      intro z
      change actualPhysicalHitKernel (actualStaticCarrierDomain_open hC) z univ≤1
      rw [actualPhysicalHitKernel_apply (actualStaticCarrierDomain_open hC) z MeasurableSet.univ]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ
    _=_:=by simp

instance {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]:
    IsFiniteMeasure (actualStaticBaseHit hC η):=
  ⟨lt_of_le_of_lt (actualStaticBaseHit_mass_le hC η) (measure_lt_top η univ)⟩

theorem actualStaticBaseHit_support {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1)):
    ∀ᵐz∂actualStaticBaseHit hC η,z.1∈C:=
  actualPhysicalHitKernel_spatial_support (actualStaticCarrierDomain_open hC) hC.measurableSet
    (fun z hz=>by change ¬z.1∉C at hz;exact not_not.mp hz) η

def actualStaticBaseScalar {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1)):Measure (ℝ×ℝ):=
  Measure.map (renewalPhysicalReport renewalScalarReportCoord) (actualStaticBaseHit hC η)

instance {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]:
    IsFiniteMeasure (actualStaticBaseScalar hC η):=by
  unfold actualStaticBaseScalar
  infer_instance

def actualStaticBaseGrouped {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))
    (G:Set ℝ):Kernel (RenewalFamily 0) (ℝ×ℝ):=
  Kernel.const _ ((actualStaticBaseScalar hC η).restrict (univ×ˢG))

instance {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](G:Set ℝ):
    IsFiniteKernel (actualStaticBaseGrouped hC η G):=by unfold actualStaticBaseGrouped;infer_instance

theorem actualStaticBaseGrouped_time_ac {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))
    (hAC:(actualStaticBaseScalar hC η).fst≪(volume:Measure ℝ))(G:Set ℝ)(g:RenewalFamily 0):
    (actualStaticBaseGrouped hC η G g).fst≪(volume:Measure ℝ):=
  (Measure.map_mono Measure.restrict_le_self measurable_fst).absolutelyContinuous.trans hAC

theorem actualStaticBaseGrouped_support {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))
    {G:Set ℝ}(hG:MeasurableSet G)(g:RenewalFamily 0):
    actualStaticBaseGrouped hC η G g (univ×ˢ Gᶜ)=0:=by
  unfold actualStaticBaseGrouped
  rw [Kernel.const_apply,Measure.restrict_apply (MeasurableSet.univ.prod hG.compl),
    show (univ×ˢGᶜ:Set (ℝ×ℝ))∩(univ×ˢG)=∅ by ext z;simp,measure_empty]

theorem actualStaticBaseGrouped_physical {C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1)){G:Set ℝ}(hG:MeasurableSet G)(g:RenewalFamily 0):
    Measure.map renewalReportLift (actualStaticBaseGrouped hC η G g)=
      (actualStaticBaseHit hC η).restrict {z|renewalScalarReportCoord z.1∈G}:=by
  let Q:=renewalPhysicalReport renewalScalarReportCoord
  have hQ:=renewalPhysicalReport_measurable renewalScalarReportCoord renewalScalarReportCoord_measurable
  change Measure.map renewalReportLift ((Measure.map Q (actualStaticBaseHit hC η)).restrict (univ×ˢG))=_
  rw [Measure.restrict_map hQ (MeasurableSet.univ.prod hG),
    Measure.map_map renewalReportLift_measurable hQ,renewalReportLift_report_inverse,Measure.map_id]
  congr 1
  ext z
  simp [Q,renewalPhysicalReport]

theorem actualStaticBase_to_firstLevel {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (w:RenewalFamily 1):
    Measure.map (renewalPhysicalReport renewalScalarReportCoord)
      ((actualStaticBaseHit hC.isClosed η).bind (actualPhysicalHitKernel (renewalTailDomain_open B a w hC.isClosed 0)))=
      renewalMixedHitKernel (n:=0) hB ha hC.isClosed 0 renewalScalarReportCoord η w:=by
  let D:=actualStaticCarrierDomain C
  let Ω:=renewalTailDomain B a w C 0
  have hD:IsOpen D:=actualStaticCarrierDomain_open hC.isClosed
  have hΩ:IsOpen Ω:=renewalTailDomain_open B a w hC.isClosed 0
  have hSub:D⊆Ω:=by
    intro z hz
    by_contra hn
    exact hz (renewalTailDomain_outside_C hB ha w C 0 z hn)
  have hBind:=actualNestedPhysicalHitKernel_bind_entrance hD
    (actualStaticCarrierDomain_compl_nonempty hCn) hΩ hSub η
  unfold actualStaticBaseHit
  rw [hBind]
  exact (renewalMixedHitKernel_physical_bind hB ha hC.isClosed 0 renewalScalarReportCoord
    renewalScalarReportCoord_measurable η w).symm

end Caloric.Actual
