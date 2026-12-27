import Caloric.ActualRenewalLiteralStageDomination
import Caloric.ActualPhysicalPairFamilyLaw

/-! A normalized isolated pair has exactly the actual original
physical sibling carrier and actual representative contact.
Rescale the complete physical first-hit kernel; each true side
is mapped to its literal original child label. No clock-index
or spatial-support ambiguity. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1050000

theorem actualNormalizedCantorRep_physical {k:ℕ}{ρ:ℝ}(hρ:0<ρ)
    {d:ℝ≥0}(hd:√(d:ℝ)=ρ^(k-1))(e:Fin k→Bool):
    (√(d:ℝ))⁻¹•actualCantorPhysicalRep ρ e=actualNormalizedCantorRep ρ e:=by
  have h:=pow_pos hρ (k-1)
  rw [←renewalScalarPoint_coord_inverse ((√(d:ℝ))⁻¹•actualCantorPhysicalRep ρ e)]
  congr 1
  change (√(d:ℝ))⁻¹*cantorPrefix pairWidth ρ e=rescaledCantorPoint ((1/2:ℝ)^18) ρ e
  rw [hd]
  unfold rescaledCantorPoint
  rw [show pairWidth=(1/2:ℝ)^18 by norm_num [pairWidth]]
  exact (div_eq_inv_mul _ _).symm

theorem actualNormalizedSibling_physical {k:ℕ}{ρ:ℝ}(hρ:0<ρ)
    {d:ℝ≥0}(hd:Real.sqrt (d:ℝ)=ρ^k)(e:Fin (k+1)→Bool):
    renewalNormalizedCarrier d (physicalSiblingCarrier d (actualCantorSiblingCenter ρ (actualWordParent e)))=
      actualNormalizedSibling ρ e:=by
  have hS:√(d:ℝ)≠0:=by rw [hd];exact (pow_pos hρ _).ne'
  let p:=actualWordParent e
  have he(b:Bool): (√(d:ℝ))⁻¹•physicalSiblingPoint d (actualCantorSiblingCenter ρ p) b=
      actualNormalizedCantorRep ρ (actualCantorChild p b):=by
    rw [actualCantorPhysicalSibling_eq hd p b]
    exact actualNormalizedCantorRep_physical hρ (by simpa using hd) _
  ext x
  change (√(d:ℝ)•x=physicalSiblingPoint d (actualCantorSiblingCenter ρ p) false∨
    √(d:ℝ)•x=physicalSiblingPoint d (actualCantorSiblingCenter ρ p) true)↔
    (x=actualNormalizedCantorRep ρ (actualCantorChild p false)∨x=actualNormalizedCantorRep ρ (actualCantorChild p true))
  have h(b:Bool):√(d:ℝ)•x=physicalSiblingPoint d (actualCantorSiblingCenter ρ p) b↔
    x=actualNormalizedCantorRep ρ (actualCantorChild p b):=by
    constructor
    · intro hx
      have hX:=congrArg (fun y:Spatial 1=>(√(d:ℝ))⁻¹•y) hx
      rw [smul_smul,inv_mul_cancel₀ hS,one_smul,he] at hX
      exact hX
    · intro hx
      rw [hx,←he,smul_smul,mul_inv_cancel₀ hS,one_smul]
  exact or_congr (h false) (h true)

/-- Physical pair parent and child labels, with actual temporal
dilation and initial right endpoint, match the precise isolated
comparison kernel used in Prop2. -/
theorem actualNormalizedIsolatedOutput_physical {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d:ℝ≥0}(hd:0<d)(hD:Real.sqrt (d:ℝ)=ρ^k)
    (e:Fin (k+1)→Bool)(t:ℝ)(x:Spatial 1)(w:RenewalPhase):
    let p:=actualWordParent e
    let b:=e (Fin.last k)
    let a:=actualCantorSiblingCenter ρ p
    Measure.map (fun z=>(timeValue z.2/(d:ℝ),actualSpatialLabel ρ ((√(d:ℝ))⁻¹•z.1)))
      (physicalSiblingStateKernel hd a w b t)=
      actualNormalizedIsolatedOutput ρ ((e,(t/(d:ℝ),x)),w):=by
  intro p b a
  let S:=physicalSiblingCarrier d a
  let A:=actualNormalizedSibling ρ e
  have hS:IsClosed S:=(isCompact_singleton.insert _).isClosed
  have hA:IsClosed A:=(actualNormalizedSibling_compact ρ e).isClosed
  let D:=physicalSiblingDomain d a w
  let y:SpaceTime 1:=(physicalSiblingPoint d a b,timeMake t)
  let R:SpaceTime 1→ℝ×(Fin (k+1)→Bool):=fun z=>(timeValue z.2,actualSpatialLabel ρ z.1)
  have hR:Measurable R:=(continuous_timeValue.measurable.comp measurable_snd).prodMk
    ((actualSpatialLabel_measurable hρ hρ3).comp measurable_fst)
  have hN:Measurable (actualParabolicNormalize (n:=1) d):=(actualParabolicNormalize_continuous d).measurable
  have hdR:0<(d:ℝ):=hd
  have hDom:actualParabolicNormalizedDomain d D=renewalAcceptedDomain A w:=by
    ext z
    change (√(d:ℝ)•z.1∉S∨renewalActualOpenAt
      (timeValue (timeMake ((d:ℝ)*timeValue z.2))/(d:ℝ)) w)↔(z.1∉A∨renewalActualOpenAt (timeValue z.2) w)
    rw [timeValue_make,show (d:ℝ)*timeValue z.2/(d:ℝ)=timeValue z.2 by field_simp [hdR.ne']]
    have hh:√(d:ℝ)•z.1∈S↔z.1∈A:=by
      change z.1∈renewalNormalizedCarrier d S↔_
      rw [actualNormalizedSibling_physical hρ hD e]
    exact or_congr (not_congr hh) Iff.rfl
  have hReport:R∘actualParabolicNormalize d=
      (fun z:SpaceTime 1=>(timeValue z.2/(d:ℝ),actualSpatialLabel ρ ((√(d:ℝ))⁻¹•z.1))):=by
    funext z;simp [R,actualParabolicNormalize,timeValue_make]
  have hK:physicalSiblingStateKernel hd a w b t=actualPhysicalHitKernel (physicalSiblingDomain_open hd a w) y:=rfl
  rw [←hReport,hK,←Measure.map_map hR hN,actualPhysicalHitKernel_parabolic_scale hd]
  have hk (U V:Set (SpaceTime 1))(hU:IsOpen U)(hV:IsOpen V)(hUV:U=V)(z:SpaceTime 1):
      actualPhysicalHitKernel hU z=actualPhysicalHitKernel hV z:=by subst V;rfl
  rw [hk _ _ _ (renewalAcceptedDomain_open hA w) hDom]
  have hWord:actualCantorChild p b=e:=(actualBinaryWordSplit k).symm_apply_apply e
  have hP:actualParabolicNormalize d y=renewalStateST (t/(d:ℝ),actualNormalizedCantorRep ρ e):=by
    apply Prod.ext
    · change (√(d:ℝ))⁻¹•physicalSiblingPoint d a b=_
      rw [actualCantorPhysicalSibling_eq hD p b,hWord]
      exact actualNormalizedCantorRep_physical hρ (by simpa using hD) e
    · simp [actualParabolicNormalize,y,renewalStateST,timeValue_make]
  rw [hP,←renewalAcceptedStateKernel_physical_hit hA w _,Measure.map_map hR renewalStateST_measurable]
  have hRep:R∘renewalStateST=renewalStateLabelRecord (actualSpatialLabel (k:=k+1) ρ):=by
    funext z;simp [R,renewalStateST,renewalStateLabelRecord,timeValue_make]
  rw [hRep]
  unfold actualNormalizedIsolatedOutput
  rw [renewalLabelAcceptedOutputKernel_apply _ _ _ _ _ (actualSpatialLabel_measurable hρ hρ3)]
  rfl

end Caloric.Actual
