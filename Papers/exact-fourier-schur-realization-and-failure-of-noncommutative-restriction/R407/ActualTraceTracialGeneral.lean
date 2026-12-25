import R407.ActualTensorStar
import R407.ActualTraceTracial
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1800000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
/-- Adjoint entries are complex conjugate transposes on any actual finite
physical localization; derived from projection commutation and testing all
measurable subsets, not assumed as a matrix-field representation theorem. -/
theorem actual_local_adjoint_slice_general (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:(volume:Measure (RealMat d)) E<∞) (t s:Γ) :
    orbitSlice D (T (orbitLocalBasis D hD E hE hEf s)) t 1
      =ᵐ[(orbitDomainMeasure D).restrict (((↑):D→RealMat d)⁻¹' E)]
      fun x=>star (orbitSlice D (star T (orbitLocalBasis D hD E hE hEf t)) s 1 x) := by
  let μ:=orbitDomainMeasure D
  let E':Set D:=((↑):D→RealMat d)⁻¹' E
  let vs:=orbitLocalBasis D hD E hE hEf s
  let vt:=orbitLocalBasis D hD E hE hEf t
  let u:D→ℂ:=orbitSlice D (T vs) t 1
  let w:D→ℂ:=orbitSlice D (star T vt) s 1
  have hu:Integrable u (μ.restrict E'):=orbitSlice_integrableOn D hD E hE hEf t (T vs)
  have hw:Integrable w (μ.restrict E'):=orbitSlice_integrableOn D hD E hE hEf s (star T vt)
  have hw':Integrable (fun x=>star (w x)) (μ.restrict E') := by
    apply hw.norm.mono' ((continuous_star.measurable.comp (orbitSlice_measurable D (star T vt) s 1)).aestronglyMeasurable)
    filter_upwards with x
    change ‖star (w x)‖≤‖w x‖
    rw [norm_star]
  apply Integrable.ae_eq_of_forall_setIntegral_eq u (fun x=>star (w x)) hu hw'
  intro A hA hAfin
  let S:Set (RealMat d):=((↑):D→RealMat d) '' A
  have hS:MeasurableSet S:=(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hA
  let W:=E∩S
  let hW:=hE.inter hS
  let hWf:volume W<∞:=(measure_mono inter_subset_left).trans_lt hEf
  let ws:=orbitLocalBasis D hD W hW hWf s
  let wt:=orbitLocalBasis D hD W hW hWf t
  have hpre : ((↑):D→RealMat d)⁻¹' W = A∩E' := by
    rw [show W=E∩S from rfl,preimage_inter,show S=((↑):D→RealMat d) '' A from rfl,
      preimage_image_eq _ Subtype.val_injective]
    exact inter_comm _ _
  have hP:=tensorVN_star_mem_general D hD T hT
  have hcomm:=congrArg (fun B:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>B vt)
    (xProjection_commutes_VN D hD (star T) hP S hS)
  have hpvt : xProjection D S hS vt=wt:=xProjection_localBasis D hD S E hS hE hEf t
  have hpvs : xProjection D S hS vs=ws:=xProjection_localBasis D hD S E hS hE hEf s
  change xProjection D S hS (star T vt)=star T (xProjection D S hS vt) at hcomm
  rw [hpvt] at hcomm
  have hI : ⟪wt,T vs⟫_ℂ=star ⟪ws,star T vt⟫_ℂ := calc
    _=⟪star T wt,vs⟫_ℂ:=(ContinuousLinearMap.adjoint_inner_left T vs wt).symm
    _=⟪xProjection D S hS (star T vt),vs⟫_ℂ:=by rw [hcomm]
    _=⟪star T vt,xProjection D S hS vs⟫_ℂ:=by
      have hself:star (xProjection (Γ:=Γ) D S hS)=xProjection D S hS:=(xProjection_selfAdjoint D S hS).star_eq
      have hh:=ContinuousLinearMap.adjoint_inner_left
        (xProjection (Γ:=Γ) D S hS) vs (star T vt)
      change ⟪star (xProjection D S hS) (star T vt),vs⟫_ℂ=⟪star T vt,xProjection D S hS vs⟫_ℂ at hh
      rwa [hself] at hh
    _=star ⟪ws,star T vt⟫_ℂ:=by rw [hpvs];exact (inner_conj_symm _ _).symm
  have hL:=orbitLocalBasis_inner D hD W hW hWf t (T vs)
  have hR:=orbitLocalBasis_inner D hD W hW hWf s (star T vt)
  change ⟪wt,T vs⟫_ℂ=∫ x in ((↑):D→RealMat d)⁻¹' W,u x ∂μ at hL
  change ⟪ws,star T vt⟫_ℂ=∫ x in ((↑):D→RealMat d)⁻¹' W,w x ∂μ at hR
  rw [hL,hR] at hI
  change (∫ x in ((↑):D→RealMat d)⁻¹' W,u x ∂μ)=
    (starRingEnd ℂ) (∫ x in ((↑):D→RealMat d)⁻¹' W,w x ∂μ) at hI
  rw [←integral_conj,hpre] at hI
  change (∫x in A,u x ∂μ.restrict E')=∫x in A,star (w x) ∂μ.restrict E'
  rw [Measure.restrict_restrict hA]
  exact hI

/-- Tracial square identity for the whole actual spatial VN algebra,
including arbitrary (not merely finite-label or simple) bounded operators. -/
theorem localizedTraceWeight_tracial_general (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    localizedTraceWeight D hD (star T*T)=localizedTraceWeight D hD (T*star T) := by
  have hP:=tensorVN_star_mem_general D hD T hT
  have hSq (A:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D) (f:orbitHilbert (Γ:=Γ) D) :
      Complex.re ⟪f,(star A*A) f⟫_ℂ=‖A f‖^2 := by
    change Complex.re ⟪f,ContinuousLinearMap.adjoint A (A f)⟫_ℂ=_
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    change Complex.re ((↑(‖A f‖:ℝ):ℂ)^(2:ℕ))=_
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  have hstar : T*star T=star (star T)*star T:=by simp only [star_star]
  rw [hstar]
  unfold localizedTraceWeight
  simp_rw [hSq,←ENNReal.tsum_eq_iSup_sum]
  congr 1
  funext E
  simp_rw [orbitLocal_output_energy D hD T hT,orbitLocal_output_energy D hD (star T) hP]
  have h1 (s:Γ) : Measurable (fun x:D=>∑'t:Γ,‖orbitSlice D (T (orbitLocalBasis D hD E.val E.property.1 E.property.2 s)) t 1 x‖ₑ^2) :=
    Measurable.ennreal_tsum (fun t=>(orbitSlice_measurable D _ t 1).enorm.pow_const 2)
  have h2 (s:Γ) : Measurable (fun x:D=>∑'t:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 s)) t 1 x‖ₑ^2) :=
    Measurable.ennreal_tsum (fun t=>(orbitSlice_measurable D _ t 1).enorm.pow_const 2)
  rw [←lintegral_tsum (fun s=>(h1 s).aemeasurable),←lintegral_tsum (fun s=>(h2 s).aemeasurable)]
  apply lintegral_congr_ae
  have h := ae_all_iff.mpr (fun t:Γ=>ae_all_iff.mpr (fun s:Γ=>actual_local_adjoint_slice_general D hD T hT E.val E.property.1 E.property.2 t s))
  filter_upwards [h] with x hx
  have hSwap : (∑'s:Γ,∑'t:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2)
      =∑'t:Γ,∑'s:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2:=ENNReal.tsum_comm
  have hn (z:ℂ):‖star z‖ₑ=‖z‖ₑ:=by simp only [←ofReal_norm,norm_star]
  calc
    _=∑'s:Γ,∑'t:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2:=by simp_rw [hx,hn]
    _=_:=hSwap

end
end R407
