import Caloric.ActualSpatialTranslation
import Caloric.ActualRenewalFixedLiveTail
import Caloric.ActualPairContactKernel

/-! Exact original physical sibling pair at scale d=λ_k²,
center a, same newest stationary phase. This is a physical
space-time absorption domain, not an abstract operator model.
After the actual first-hit normalization it is the verified
symmetric unit pair. Source-only pending own next slot. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 950000

def physicalSiblingPoint (d:ℝ≥0)(a:Spatial 1)(i:Bool):Spatial 1:=
  √(d:ℝ)•pairPoint i+a

def physicalSiblingCarrier (d:ℝ≥0)(a:Spatial 1):Set (Spatial 1):=
  {physicalSiblingPoint d a false,physicalSiblingPoint d a true}

def physicalSiblingDomain (d:ℝ≥0)(a:Spatial 1)(w:RenewalPhase):Set (SpaceTime 1):=
  {z|z.1∉physicalSiblingCarrier d a∨renewalActualOpenAt (timeValue z.2/(d:ℝ)) w}

def physicalSiblingNormalize (d:ℝ≥0)(a:Spatial 1)(z:SpaceTime 1):SpaceTime 1:=
  actualParabolicNormalize d (actualSpatialTranslate (-a) z)

theorem physicalSiblingNormalize_continuous (d:ℝ≥0)(a:Spatial 1):
    Continuous (physicalSiblingNormalize d a):=
  (actualParabolicNormalize_continuous d).comp (actualSpatialTranslate_continuous (-a))

theorem physicalSiblingNormalize_point {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(i:Bool)(s:ℝ):
    physicalSiblingNormalize d a (physicalSiblingPoint d a i,timeMake s)=
      (pairPoint i,timeMake (s/(d:ℝ))):=by
  have h:0<(d:ℝ):=hd
  have hs:√(d:ℝ)≠0:=(sqrt_pos.2 h).ne'
  apply Prod.ext
  · change (√(d:ℝ))⁻¹•(√(d:ℝ)•pairPoint i+a+ -a)=pairPoint i
    rw [add_neg_cancel_right,smul_smul,inv_mul_cancel₀ hs,one_smul]
  · change timeMake (timeValue (timeMake s)/(d:ℝ))=_
    rw [timeValue_make]

theorem physicalSiblingNormalize_membership {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(z:SpaceTime 1):
    z.1∈physicalSiblingCarrier d a↔(physicalSiblingNormalize d a z).1∈physicalPair:=by
  have h:0<(d:ℝ):=hd
  have hs:√(d:ℝ)≠0:=(sqrt_pos.2 h).ne'
  rw [physicalPair_is_two]
  change z.1=physicalSiblingPoint d a false∨z.1=physicalSiblingPoint d a true↔
    (physicalSiblingNormalize d a z).1=pairPoint false∨
      (physicalSiblingNormalize d a z).1=pairPoint true
  have he(i:Bool):z.1=physicalSiblingPoint d a i↔
      (physicalSiblingNormalize d a z).1=pairPoint i:=by
    unfold physicalSiblingNormalize actualParabolicNormalize actualSpatialTranslate physicalSiblingPoint
    constructor
    · intro hi
      rw [hi]
      change (√(d:ℝ))⁻¹•(√(d:ℝ)•pairPoint i+a+ -a)=pairPoint i
      rw [add_neg_cancel_right,smul_smul,inv_mul_cancel₀ hs,one_smul]
    · intro hi
      change (√(d:ℝ))⁻¹•(z.1+ -a)=pairPoint i at hi
      have hq:=congrArg (fun y:Spatial 1=>√(d:ℝ)•y) hi
      rw [smul_smul,mul_inv_cancel₀ hs,one_smul] at hq
      have hh:=congrArg (fun y:Spatial 1=>y+a) hq
      simpa only [add_assoc,neg_add_cancel,add_zero] using hh
  exact or_congr (he false) (he true)

theorem physicalSiblingDomain_eq_preimage {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(w:RenewalPhase):
    physicalSiblingDomain d a w=
      physicalSiblingNormalize d a ⁻¹' renewalAcceptedDomain physicalPair w:=by
  ext z
  have hm:=physicalSiblingNormalize_membership hd a z
  unfold physicalSiblingDomain renewalAcceptedDomain
  change (z.1∉physicalSiblingCarrier d a∨renewalActualOpenAt (timeValue z.2/(d:ℝ)) w)↔
    ((physicalSiblingNormalize d a z).1∉physicalPair∨
      renewalActualOpenAt (timeValue (physicalSiblingNormalize d a z).2) w)
  rw [show timeValue (physicalSiblingNormalize d a z).2=timeValue z.2/(d:ℝ) by
    unfold physicalSiblingNormalize actualParabolicNormalize actualSpatialTranslate;rw [timeValue_make],hm]

theorem physicalSiblingDomain_open {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(w:RenewalPhase):
    IsOpen (physicalSiblingDomain d a w):=by
  rw [physicalSiblingDomain_eq_preimage hd a w]
  exact (renewalAcceptedDomain_open physicalPair_closed w).preimage
    (physicalSiblingNormalize_continuous d a)

theorem physicalSiblingKernel_scale {d:ℝ≥0}(hd:0<d)(a:Spatial 1)(w:RenewalPhase)(z:SpaceTime 1):
    Measure.map (physicalSiblingNormalize d a)
      (actualPhysicalHitKernel (physicalSiblingDomain_open hd a w) z)=
      actualPhysicalHitKernel (renewalAcceptedDomain_open physicalPair_closed w)
        (physicalSiblingNormalize d a z):=by
  let N:=actualParabolicNormalize (n:=1) d
  let T:=actualSpatialTranslate (-a)
  let V:=renewalAcceptedDomain physicalPair w
  let D:=actualParabolicDenormalize (n:=1) d
  let U:=N⁻¹' V
  have hV:IsOpen V:=renewalAcceptedDomain_open physicalPair_closed w
  have hU:IsOpen U:=hV.preimage (actualParabolicNormalize_continuous d)
  have hT:Measurable T:=(actualSpatialTranslate_continuous (-a)).measurable
  have hN:Measurable N:=(actualParabolicNormalize_continuous d).measurable
  have hDU:physicalSiblingDomain d a w=T⁻¹' U:=physicalSiblingDomain_eq_preimage hd a w
  have hUN:actualParabolicNormalizedDomain d U=V:=by
    ext y
    change actualParabolicNormalize d (actualParabolicDenormalize d y)∈V↔y∈V
    rw [actualParabolicNormalize_denormalize hd]
  have h1:=actualPhysicalHitKernel_spatial_translate (-a) hU z
  have h2:=actualPhysicalHitKernel_parabolic_scale hd hU (T z)
  change Measure.map (N∘T) (actualPhysicalHitKernel (physicalSiblingDomain_open hd a w) z)=_
  rw [←Measure.map_map hN hT]
  have hk (A B:Set (SpaceTime 1))(hA:IsOpen A)(hB:IsOpen B)(he:A=B):
      actualPhysicalHitKernel hA z=actualPhysicalHitKernel hB z:=by subst B;rfl
  have hEq:actualPhysicalHitKernel (physicalSiblingDomain_open hd a w) z=
      actualPhysicalHitKernel (hU.preimage (actualSpatialTranslate_continuous (-a))) z:=
    hk _ _ _ _ hDU
  rw [hEq,h1]
  have hk' (A B:Set (SpaceTime 1))(hA:IsOpen A)(hB:IsOpen B)(he:A=B)(y:SpaceTime 1):
      actualPhysicalHitKernel hA y=actualPhysicalHitKernel hB y:=by subst B;rfl
  have h2':actualPhysicalHitKernel (actualParabolicNormalizedDomain_open d hU) (N (T z))=
      actualPhysicalHitKernel hV (N (T z)):=
    hk' _ _ _ _ hUN (N (T z))
  exact h2.trans h2' 

end Caloric.Actual
