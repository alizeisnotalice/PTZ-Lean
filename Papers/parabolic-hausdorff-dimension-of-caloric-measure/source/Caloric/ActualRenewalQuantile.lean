import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Genuine Borel realization of an arbitrary real conditional
probability law by an independent uniform variable. The source's
conditional position probabilities may be singular (e.g. Cantor
supported); no product Lebesgue density in the position is presumed.
The quantile is chosen from the actual kernel CDF, and therefore
is measurable in the same past σ-algebra when the kernel is.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

def renewalUnitUniform:Measure ℝ:=(volume:Measure ℝ).restrict (Ioo 0 1)
instance renewalUnitUniform_probability:IsProbabilityMeasure renewalUnitUniform:=by
  constructor
  rw [renewalUnitUniform,Measure.restrict_apply_univ,Real.volume_Ioo]
  norm_num

open scoped Classical in
def renewalMeasureQuantile (μ:Measure ℝ)(u:ℝ):ℝ:=
  if 0<u∧u<1 then sInf {x|u≤cdf μ x} else 0

theorem renewalQuantile_level_nonempty (μ:Measure ℝ){u:ℝ}(hu:u<1):
    {x:ℝ|u≤cdf μ x}.Nonempty:=by
  obtain ⟨x,hx⟩:=((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu)).exists
  exact ⟨x,hx.le⟩

theorem renewalQuantile_level_bddBelow (μ:Measure ℝ){u:ℝ}(hu:0<u):
    BddBelow {x:ℝ|u≤cdf μ x}:=by
  obtain ⟨x,hx⟩:=((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu)).exists
  refine ⟨x,?_⟩
  intro y hy
  by_contra! h
  exact (not_le_of_gt hx) ((show u≤cdf μ y from hy).trans (monotone_cdf μ h.le))

/-- Exact quantile sublevel equivalence on (0,1). The delicate
boundary is handled by the genuine right-continuity of the CDF,
via its rational infimum identity, not pointwise continuity. -/
theorem renewalMeasureQuantile_le_iff (μ:Measure ℝ){u:ℝ}(hu:0<u)(hu1:u<1)(x:ℝ):
    renewalMeasureQuantile μ u≤x↔u≤cdf μ x:=by
  classical
  rw [renewalMeasureQuantile,if_pos ⟨hu,hu1⟩]
  let A:Set ℝ:={y|u≤cdf μ y}
  have hN:A.Nonempty:=renewalQuantile_level_nonempty μ hu1
  have hB:BddBelow A:=renewalQuantile_level_bddBelow μ hu
  constructor
  · intro h
    rw [←StieltjesFunction.iInf_rat_gt_eq (cdf μ) x]
    haveI:Nonempty {q:ℚ // x<(q:ℝ)}:=by
      obtain ⟨q,hq⟩:=exists_rat_gt x
      exact ⟨⟨q,hq⟩⟩
    apply le_ciInf
    intro q
    have hlt:sInf A<(q.val:ℝ):=h.trans_lt q.property
    obtain ⟨y,hy,hY⟩:=(csInf_lt_iff hB hN).mp hlt
    exact hy.trans (monotone_cdf μ hY.le)
  · intro h
    exact csInf_le hB h

variable {W:Type*}[MeasurableSpace W]

def renewalKernelQuantile (κ:Kernel W ℝ)(v:W×ℝ):ℝ:=
  renewalMeasureQuantile (κ v.1) v.2

theorem renewalKernelCDF_measurable (κ:Kernel W ℝ)[IsMarkovKernel κ](x:ℝ):
    Measurable (fun w=>cdf (κ w) x):=by
  simp_rw [cdf_eq_real,measureReal_def]
  exact (Kernel.measurable_coe _ measurableSet_Iic).ennreal_toReal

theorem renewalKernelQuantile_measurable (κ:Kernel W ℝ)[IsMarkovKernel κ]:
    Measurable (renewalKernelQuantile κ):=by
  classical
  apply measurable_of_Iic
  intro x
  let A:Set (W×ℝ):={v|0<v.2∧v.2<1}
  let B:Set (W×ℝ):={v|v.2≤cdf (κ v.1) x}
  let C:Set (W×ℝ):={v|0≤x}
  have hA:MeasurableSet A:=(measurableSet_lt (measurable_const:Measurable (fun _:W×ℝ=>(0:ℝ)))
    (measurable_snd:Measurable (Prod.snd:W×ℝ→ℝ))).inter
    (measurableSet_lt (measurable_snd:Measurable (Prod.snd:W×ℝ→ℝ))
    (measurable_const:Measurable (fun _:W×ℝ=>(1:ℝ))))
  have hB:MeasurableSet B:=measurableSet_le measurable_snd
    ((renewalKernelCDF_measurable κ x).comp measurable_fst)
  have hC:MeasurableSet C:=MeasurableSet.const _
  have he:renewalKernelQuantile κ ⁻¹' Iic x=(A∩B)∪(Aᶜ∩C):=by
    ext v
    by_cases hv:v∈A
    · have hh:0<v.2∧v.2<1:=hv
      change renewalMeasureQuantile (κ v.1) v.2≤x↔_
      rw [renewalMeasureQuantile_le_iff _ hh.1 hh.2]
      simp [A,B,C,hh]
    · change renewalMeasureQuantile (κ v.1) v.2≤x↔_
      have hn:¬(0<v.2∧v.2<1):=hv
      rw [renewalMeasureQuantile,if_neg hn]
      simp [A,B,C,hn]
  rw [he]
  exact (hA.inter hB).union (hA.compl.inter hC)

/-- Uniform measure of a CDF cutoff, including the endpoints c=0,1.
A strict-vs-weak cutoff at 1 contributes no Lebesgue mass. -/
theorem renewalUnitUniform_Iic {c:ℝ}(h0:0≤c)(h1:c≤1):
    renewalUnitUniform (Iic c)=ENNReal.ofReal c:=by
  rw [renewalUnitUniform,Measure.restrict_apply measurableSet_Iic]
  have hL:Ioo (0:ℝ) c⊆Iic c∩Ioo 0 1:=fun x hx=>⟨hx.2.le,hx.1,hx.2.trans_le h1⟩
  have hU:Iic c∩Ioo (0:ℝ) 1⊆Ioc 0 c:=fun x hx=>⟨hx.2.1,hx.1⟩
  have hA:=measure_mono (μ:=(volume:Measure ℝ)) hL
  have hB:=measure_mono (μ:=(volume:Measure ℝ)) hU
  rw [Real.volume_Ioo,sub_zero] at hA
  rw [Real.volume_Ioc,sub_zero] at hB
  exact le_antisymm hB hA

/-- Actual position law for each kernel parameter, even if atomic,
singular continuous or arbitrary mixed. -/
theorem renewalKernelQuantile_law (κ:Kernel W ℝ)[IsMarkovKernel κ](w:W):
    Measure.map (fun u=>renewalKernelQuantile κ (w,u)) renewalUnitUniform=κ w:=by
  let Q:ℝ→ℝ:=fun u=>renewalKernelQuantile κ (w,u)
  have hQ:Measurable Q:=(renewalKernelQuantile_measurable κ).comp
    (measurable_const.prodMk measurable_id)
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hQ measurableSet_Iic]
  have he:Q ⁻¹' Iic x ∩ Ioo (0:ℝ) 1=Iic (cdf (κ w) x)∩Ioo 0 1:=by
    ext u
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨(renewalMeasureQuantile_le_iff (κ w) h2.1 h2.2 x).mp h1,h2⟩
    · rintro ⟨h1,h2⟩
      exact ⟨(renewalMeasureQuantile_le_iff (κ w) h2.1 h2.2 x).mpr h1,h2⟩
  rw [renewalUnitUniform,Measure.restrict_apply (hQ measurableSet_Iic),he,
    ←Measure.restrict_apply measurableSet_Iic,←renewalUnitUniform,
    renewalUnitUniform_Iic (cdf_nonneg _ _) (cdf_le_one _ _),ofReal_cdf]

/-- Actual joint environment/location law: independent uniform
sampling reconstructs the full composition-product of any Markov
kernel and environmental law, not just one spatial half-line. -/
theorem renewalKernelQuantile_joint_law (μ:Measure W)[SFinite μ]
    (κ:Kernel W ℝ)[IsMarkovKernel κ]:
    Measure.map (fun v:W×ℝ=>(v.1,renewalKernelQuantile κ v))
      (μ.prod renewalUnitUniform)=μ ⊗ₘ κ:=by
  let F:W×ℝ→W×ℝ:=fun v=>(v.1,renewalKernelQuantile κ v)
  have hF:Measurable F:=measurable_fst.prodMk (renewalKernelQuantile_measurable κ)
  ext A hA
  rw [Measure.map_apply hF hA,Measure.prod_apply (hF hA),Measure.compProd_apply hA]
  apply lintegral_congr
  intro w
  have hQ:Measurable (fun u=>renewalKernelQuantile κ (w,u)):=
    (renewalKernelQuantile_measurable κ).comp (measurable_const.prodMk measurable_id)
  have he:Prod.mk w ⁻¹' (F ⁻¹' A)=
      (fun u=>renewalKernelQuantile κ (w,u)) ⁻¹' (Prod.mk w ⁻¹' A):=rfl
  rw [he,←Measure.map_apply hQ (measurable_prodMk_left hA),renewalKernelQuantile_law κ w]

/-- Source-only adapted sampler: for any smaller past σ-algebra,
the quantile is measurable there with independent uniform u fixed,
provided the actual probability kernel is past-measurable.
No choice of future-dependent conditional version. -/
theorem renewalMeasureQuantile_past
    (m:MeasurableSpace W)(K:W→Measure ℝ)(hK:Measurable[m] K)
    (hP:∀w,IsProbabilityMeasure (K w))(u:ℝ):
    Measurable[m] (fun w=>renewalMeasureQuantile (K w) u):=by
  let κ:@Kernel W ℝ m inferInstance:={toFun:=K,measurable':=hK}
  letI:IsMarkovKernel κ:=⟨hP⟩
  exact (renewalKernelQuantile_measurable κ).comp
    (measurable_id.prodMk (measurable_const:Measurable[m] (fun _:W=>u)))

end Caloric.Actual
