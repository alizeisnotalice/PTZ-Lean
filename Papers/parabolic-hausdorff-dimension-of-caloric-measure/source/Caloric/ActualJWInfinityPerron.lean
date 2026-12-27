import Caloric.ActualJWInfinityChartLaw
import Caloric.ActualPlanarComplexTransport
import Caloric.ActualEllipticDCApprox

/-! Genuine analytic PWB at infinity in its conformal inversion
chart, using the independently proved actual bounded complex
Perron resolutivity. The local harmonic transformation in
ActualJWConformalHarmonic and exact domain chart geometry ensure
this is the actual conformal chart, not merely a named equilibrium
measure. The separate proof that the log equilibrium represents
this PWB problem is NOT asserted here. Source-only. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex
set_option maxHeartbeats 1500000

theorem jwComplexExit_frontier_full {D:Set ℂ}(hD:IsOpen D){z:ℂ}(hz:z∈D):
    jwComplexExit D z (frontier D)ᶜ=0:=by
  unfold jwComplexExit
  rw [Measure.map_apply diskCoordinate.continuous.measurable isClosed_frontier.measurableSet.compl,
    Set.preimage_compl,planarChart_frontier]
  exact harmonicMeasure_frontier_null_actual (hD.preimage diskCoordinate.continuous)
    (by simpa using hz:diskCoordinate.symm z∈diskCoordinate ⁻¹' D)

theorem jw_complexPerronUpper_frontier_congr {D:Set ℂ}{f g:ℂ→ℝ}
    (hEq:EqOn f g (frontier D))(z:ℂ):
    complexPerronUpper D f z=complexPerronUpper D g z:=by
  have hClasses:∀v,complexUpperClass D f v↔complexUpperClass D g v:=by
    intro v
    constructor
    · intro hv
      refine ⟨hv.1,hv.2.1,hv.2.2.1,?_⟩
      intro w hw ε hε
      simpa only [hEq hw] using hv.2.2.2 w hw ε hε
    · intro hv
      refine ⟨hv.1,hv.2.1,hv.2.2.1,?_⟩
      intro w hw ε hε
      simpa only [←hEq hw] using hv.2.2.2 w hw ε hε
  unfold complexPerronUpper
  simp_rw [hClasses]

/-- Analytic upper/lower Perron problem in the true chart at
infinity. A physical boundary datum is pulled to the finite
coordinate by inversion. -/
def jwInfinityPerronUpper (K:Set ℂ)(f:ℂ→ℝ):EReal:=
  complexPerronUpper (jwInfinityChart K) (fun z=>f z⁻¹) 0

def jwInfinityPerronLower (K:Set ℂ)(f:ℂ→ℝ):EReal:=
  complexPerronLower (jwInfinityChart K) (fun z=>f z⁻¹) 0

theorem jwInfinityPWB_resolutive {K:Set ℂ}
    (hO:IsOpen (jwInfinityChart K))(hB:Bornology.IsBounded (jwInfinityChart K))
    (f:ℂ→ᵇℝ):
    jwInfinityPerronUpper K f=((∫w,f w∂jwInfinityChartLaw K:ℝ):EReal) ∧
      jwInfinityPerronLower K f=((∫w,f w∂jwInfinityChartLaw K:ℝ):EReal):=by
  let D:=jwInfinityChart K
  have hz:(0:ℂ)∈D:=Or.inl rfl
  have hK:IsCompact (frontier D):=
    (isCompact_iff_isClosed_bounded).2 ⟨isClosed_frontier,
      hB.closure.subset frontier_subset_closure⟩
  have hZero:∀z∈frontier D,z≠0:=by
    intro z h he
    subst z
    rw [frontier,hO.interior_eq] at h
    exact h.2 hz
  have hCont:ContinuousOn (fun z:ℂ=>f z⁻¹) (frontier D):=
    fun z hz=> (f.continuous.continuousAt.comp (continuousAt_inv₀ (hZero z hz))).continuousWithinAt
  obtain ⟨g,hEq⟩:=ellipticContinuousOn_compact_extend hK hCont
  have hEq':EqOn (fun z:ℂ=>f z⁻¹) g (frontier D):=fun z hz=>(hEq z hz).symm
  have hFull:=jwComplexExit_frontier_full hO hz
  have hAE:∀ᵐw∂jwComplexExit D 0,w∈frontier D:=ae_iff.mpr hFull
  have hData:(fun z:ℂ=>f z⁻¹)=ᵐ[jwComplexExit D 0] g:=
    hAE.mono (fun w hw=>hEq' hw)
  have hInt:(∫w,f w∂jwInfinityChartLaw K)=∫w,g w∂complexBrownianMeasure D 0:=by
    unfold jwInfinityChartLaw
    rw [integral_map measurable_inv.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    change (∫z,f z⁻¹∂jwComplexExit D 0)=(∫z,g z∂jwComplexExit D 0)
    exact integral_congr_ae hData
  have hRes:=actual_complex_PWB_resolutive hO hB g hz
  refine ⟨?_,?_⟩
  · unfold jwInfinityPerronUpper
    rw [jw_complexPerronUpper_frontier_congr hEq',hInt]
    exact hRes.1
  · unfold jwInfinityPerronLower complexPerronLower
    have he:EqOn (fun z:ℂ=>-f z⁻¹) (fun z=>-g z) (frontier D):=fun z hz=>congrArg Neg.neg (hEq' hz)
    rw [jw_complexPerronUpper_frontier_congr he,hInt]
    exact hRes.2

theorem jwInfinityPWB_representation_unique {K:Set ℂ}
    (hO:IsOpen (jwInfinityChart K))(hB:Bornology.IsBounded (jwInfinityChart K))
    (ν:Measure ℂ)[IsFiniteMeasure ν]
    (hRep:∀f:ℂ→ᵇℝ,jwInfinityPerronUpper K f=((∫w,f w∂ν:ℝ):EReal)):
    ν=jwInfinityChartLaw K:=by
  haveI:IsFiniteMeasure (jwInfinityChartLaw K):=by
    unfold jwInfinityChartLaw jwComplexExit harmonicMeasure
    infer_instance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact EReal.coe_eq_coe_iff.mp ((hRep f).symm.trans (jwInfinityPWB_resolutive hO hB f).1)

/-- Exact specialized analytic PWB representation of the original
normalized compact K at infinity; its representing measure is
the actual Möbius pushforward of the original finite-pole law.
No logarithmic-capacity comparison or Jones--Wolff dimension
conclusion is assumed here. -/
theorem jwOriginalInfinityPWB_resolutive {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D){x:ℂ}(hx:x∈D)(f:ℂ→ᵇℝ):
    jwInfinityPerronUpper (jwInvertedCompact D x) f=
      ((∫w,f w∂Measure.map (jwInvertAround x) (jwComplexExit D x):ℝ):EReal)∧
    jwInfinityPerronLower (jwInvertedCompact D x) f=
      ((∫w,f w∂Measure.map (jwInvertAround x) (jwComplexExit D x):ℝ):EReal):=by
  have h:=jwInfinityPWB_resolutive (jwInfinityChart_open hD hx) (jwInfinityChart_bounded hB hx) f
  rw [jwInfinityChartLaw_original hD hx] at h
  exact h

end Caloric.Actual
