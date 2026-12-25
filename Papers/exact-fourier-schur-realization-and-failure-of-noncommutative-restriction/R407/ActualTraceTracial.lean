import R407.ActualTraceSlices
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

lemma orbitSlice_measurable (f:orbitHilbert (Γ:=Γ) D) (t r:Γ) : Measurable (orbitSlice D f t r) :=
  (Lp.stronglyMeasurable f).measurable.comp (measurable_prodMk_right.comp measurable_prodMk_right)

include ρ hDX hU hdis in
/-- Adjoint entries are complex conjugate transposes on any actual finite
physical localization; derived from projection commutation and testing all
measurable subsets, not assumed as a matrix-field representation theorem. -/
theorem actual_local_adjoint_slice (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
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
  have hP:=tensorVN_star_mem D hD ρ hDX hU hdis T hT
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

include hD in
lemma orbitLocal_output_energy (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:(volume:Measure (RealMat d)) E<∞) (s:Γ) :
    ENNReal.ofReal (‖T (orbitLocalBasis D hD E hE hEf s)‖^2)=
      ∫⁻x:D in (((↑):D→RealMat d)⁻¹' E),∑'t:Γ,‖orbitSlice D (T (orbitLocalBasis D hD E hE hEf s)) t 1 x‖ₑ^2 ∂orbitDomainMeasure D := by
  letI := orbitDomain_sigmaFinite D hD
  let f:=T (orbitLocalBasis D hD E hE hEf s)
  let E':Set D:=((↑):D→RealMat d)⁻¹' E
  let S:Set ((D×Γ)×Γ):=(E'×ˢ (Set.univ:Set Γ))×ˢ ({1}:Set Γ)
  have hSm:MeasurableSet S:=((measurable_subtype_coe hE).prod MeasurableSet.univ).prod (measurableSet_singleton 1)
  have hF:(fun p:((D×Γ)×Γ)=>‖f p‖ₑ^2)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      S.indicator (fun p=>‖f p‖ₑ^2) := by
    filter_upwards [tensor_localBasis_support D hD T hT E hE hEf s] with p hp
    by_cases h:p∈S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      have hn:p.1.1.val∉E∨p.2≠1:=by
        by_cases hx:p.1.1.val∈E
        · right
          intro hr
          exact h (by simp [S,E',hx,hr])
        · exact Or.inl hx
      have hfzero:=hp hn
      change f p=0 at hfzero
      simp [hfzero]
  change ENNReal.ofReal (‖f‖^2)=_
  rw [actualLp2_energy f,lintegral_congr_ae hF,lintegral_indicator hSm]
  change (∫⁻p,‖f p‖ₑ^2 ∂(((orbitDomainMeasure D).prod (Measure.count:Measure Γ)).prod Measure.count).restrict S) = _
  rw [show S=(E'×ˢ (Set.univ:Set Γ))×ˢ ({1}:Set Γ) from rfl,←Measure.prod_restrict,
    ←Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_singleton,Measure.count_singleton,one_smul,Measure.prod_dirac]
  rw [(measurableEmbedding_prod_mk_right (1:Γ)).lintegral_map]
  rw [lintegral_prod]
  · simp_rw [lintegral_count]
    rfl
  · exact (((Lp.stronglyMeasurable f).measurable.comp measurable_prodMk_right).enorm.pow_const 2).aemeasurable

include ρ hDX hU hdis in
/-- Tracial square identity for the whole actual spatial VN algebra,
including arbitrary (not merely finite-label or simple) bounded operators. -/
theorem localizedTraceWeight_tracial (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    localizedTraceWeight D hD (star T*T)=localizedTraceWeight D hD (T*star T) := by
  have hP:=tensorVN_star_mem D hD ρ hDX hU hdis T hT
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
  have h := ae_all_iff.mpr (fun t:Γ=>ae_all_iff.mpr (fun s:Γ=>actual_local_adjoint_slice ρ D hD hDX hU hdis T hT E.val E.property.1 E.property.2 t s))
  filter_upwards [h] with x hx
  have hSwap : (∑'s:Γ,∑'t:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2)
      =∑'t:Γ,∑'s:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2:=ENNReal.tsum_comm
  have hn (z:ℂ):‖star z‖ₑ=‖z‖ₑ:=by simp only [←ofReal_norm,norm_star]
  calc
    _=∑'s:Γ,∑'t:Γ,‖orbitSlice D (star T (orbitLocalBasis D hD E.val E.property.1 E.property.2 t)) s 1 x‖ₑ^2:=by simp_rw [hx,hn]
    _=_:=hSwap

end
end R407
