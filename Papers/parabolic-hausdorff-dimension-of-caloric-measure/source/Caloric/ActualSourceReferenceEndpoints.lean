import Caloric.ActualBlockReferenceRestriction
import Caloric.ActualAllPoleOpenBlock
import Caloric.ActualCoordinateGaugeLift

/-! No endpoint mass is lost when the actual retained reference law
from the lower face is restricted to the closed seven-unit block.
Every original reference entrance is spatially absolutely continuous;
the carrier is null and all later fixed-time hits are genuine Gaussian
null events. Source-only until actual kernel check. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1000000

theorem actualReferenceHit_fixed_time_zero {C:Set (Spatial 1)}
    (hC:IsClosed C)(hNull:(volume:Measure (Spatial 1)) C=0)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hSub:actualStaticCarrierDomain C⊆Ω)(a:ℝ):
    actualReferenceHit hΩ C {z|timeValue z.2=a}=0:=by
  let S:Set (SpaceTime 1):={z|timeValue z.2=a}
  let μ:Measure (Spatial 1):=volume.withDensity (allPoleEntranceWeight C)
  let Z:Spatial 1→SpaceTime 1:=fun x=>(x,timeMake 0)
  have hS:MeasurableSet S:=measurableSet_eq_fun
    (continuous_timeValue.measurable.comp measurable_snd) measurable_const
  have hZ:Measurable Z:=measurable_id.prodMk measurable_const
  have hμ:μ≪(volume:Measure (Spatial 1)):=withDensity_absolutelyContinuous _ _
  have hμC:μ C=0:=hμ hNull
  have hOut:∀ᵐx∂μ,x∉C:=by
    rw [ae_iff]
    rw [show {x:Spatial 1|¬x∉C}=C by ext x;simp]
    exact hμC
  unfold actualReferenceHit allPoleEntranceLaw
  change ((Measure.map Z μ).bind (actualPhysicalHitKernel hΩ)) S=0
  rw [Measure.bind_apply hS (Kernel.measurable _).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hS) hZ]
  have he:(fun x=>actualPhysicalHitKernel hΩ (Z x) S)=ᵐ[μ](fun _=>0):=by
    filter_upwards [hOut] with x hx
    exact actualAllPole_no_time_atom hC.measurableSet hNull hΩ hSub (hSub hx) a
  rw [lintegral_congr_ae he,lintegral_zero]

theorem actualBlockReference_dominated_before_end {D:Set (SpaceTime 1)}
    (hD:IsClosed D)(C:Set (Spatial 1))(hC:IsClosed C)
    (hNull:(volume:Measure (Spatial 1)) C=0)
    (hSub:actualStaticCarrierDomain C⊆Dᶜ)(b:ℝ):
    actualReferenceHit (hD.inter (actualTimeBand_closed 0 b)).isOpen_compl C≪
      (actualReferenceHit hD.isOpen_compl C).restrict {z|timeValue z.2<b}:=by
  let ν:=actualReferenceHit hD.isOpen_compl C
  let T:Set (SpaceTime 1):={z|timeValue z.2<b}
  let S:Set (SpaceTime 1):={z|timeValue z.2=b}
  have hS:ν S=0:=actualReferenceHit_fixed_time_zero hC hNull hD.isOpen_compl hSub b
  rw [actualBlockReference_forward_restrict hD C b]
  change ν.restrict (actualTimeBand 0 b)≪ν.restrict T
  refine Measure.AbsolutelyContinuous.mk ?_
  intro E hE h0
  rw [Measure.restrict_apply hE] at h0 ⊢
  have hIn:E∩actualTimeBand 0 b⊆(E∩T)∪S:=by
    intro z hz
    rcases lt_or_eq_of_le hz.2.2 with ht|ht
    · exact Or.inl ⟨hz.1,ht⟩
    · exact Or.inr ht
  have hU:ν ((E∩T)∪S)≤0:=by
    refine (measure_union_le _ _).trans_eq ?_
    rw [h0,hS,zero_add]
  exact le_antisymm ((measure_mono hIn).trans hU) zero_le

end Caloric.Actual
