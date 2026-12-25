import R407.ActualTraceCommutants
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

include hD in
lemma orbitDomain_sigmaFinite : SigmaFinite (orbitDomainMeasure D) := by
  unfold orbitDomainMeasure
  refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
  · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
  · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]

lemma xProjection_selfAdjoint (S:Set (RealMat d)) (hS:MeasurableSet S) :
    IsSelfAdjoint (xProjection (Γ:=Γ) D S hS) := by
  let Q:=xProjection (Γ:=Γ) D S hS
  change ContinuousLinearMap.adjoint Q=Q
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [xProjection_ae D S hS g,xProjection_ae D S hS f] with p hg hf
  change ⟪Q g p,f p⟫_ℂ=⟪g p,Q f p⟫_ℂ
  rw [show Q g p=if p.1.1.val∈S then g p else 0 from hg,
    show Q f p=if p.1.1.val∈S then f p else 0 from hf]
  by_cases h:p.1.1.val∈S <;> simp [h]

def orbitSlice (f:orbitHilbert (Γ:=Γ) D) (t r:Γ) (x:D) : ℂ := f ((x,t),r)

include hD in
lemma localBasis_restrict_measure (S:Set (RealMat d)) (t:Γ) :
    (orbitProductMeasure (Γ:=Γ) D).restrict (localizedBasisSet D S t) =
      Measure.map (fun x:D=>((x,t),(1:Γ))) ((orbitDomainMeasure D).restrict (((↑):D→RealMat d)⁻¹' S)) := by
  letI := orbitDomain_sigmaFinite D hD
  unfold orbitProductMeasure localizedBasisSet
  rw [←Measure.prod_restrict,←Measure.prod_restrict,Measure.restrict_singleton,Measure.restrict_singleton,
    Measure.count_singleton,Measure.count_singleton,one_smul,one_smul,Measure.prod_dirac,Measure.prod_dirac,
    Measure.map_map measurable_prodMk_right measurable_prodMk_right]
  rfl

include hD in
lemma orbitLocalBasis_inner (S:Set (RealMat d)) (hS:MeasurableSet S)
    (hSf:(volume:Measure (RealMat d)) S<∞) (t:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    ⟪orbitLocalBasis D hD S hS hSf t,f⟫_ℂ =
      ∫x in (((↑):D→RealMat d)⁻¹' S),orbitSlice D f t 1 x ∂orbitDomainMeasure D := by
  have heq:(fun p:((D×Γ)×Γ)=>⟪orbitLocalBasis D hD S hS hSf t p,f p⟫_ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      (localizedBasisSet D S t).indicator (⇑f) := by
    filter_upwards [orbitLocalBasis_ae D hD S hS hSf t] with p hp
    rw [hp]
    by_cases h:p∈localizedBasisSet D S t <;> simp [h,RCLike.inner_apply]
  rw [L2.inner_def,integral_congr_ae heq,integral_indicator (localizedBasisSet_measurable D hS t),
    localBasis_restrict_measure D hD S t]
  exact ((measurableEmbedding_prod_mk_right (1:Γ)).comp (measurableEmbedding_prod_mk_right t)).integral_map _

include hD in
lemma orbitSlice_integrableOn (S:Set (RealMat d)) (hS:MeasurableSet S)
    (hSf:(volume:Measure (RealMat d)) S<∞) (t:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    IntegrableOn (orbitSlice D f t 1) (((↑):D→RealMat d)⁻¹' S) (orbitDomainMeasure D) := by
  have hi:=L2.integrable_inner (𝕜:=ℂ) (orbitLocalBasis D hD S hS hSf t) f
  have heq:(fun p:((D×Γ)×Γ)=>⟪orbitLocalBasis D hD S hS hSf t p,f p⟫_ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      (localizedBasisSet D S t).indicator (⇑f) := by
    filter_upwards [orbitLocalBasis_ae D hD S hS hSf t] with p hp
    rw [hp]
    by_cases h:p∈localizedBasisSet D S t <;> simp [h,RCLike.inner_apply]
  have hi':Integrable ((localizedBasisSet D S t).indicator (⇑f)) (orbitProductMeasure (Γ:=Γ) D) := hi.congr heq
  have hi'':Integrable (⇑f) ((orbitProductMeasure (Γ:=Γ) D).restrict (localizedBasisSet D S t)) :=
    (integrable_indicator_iff (localizedBasisSet_measurable D hS t)).mp hi'
  rw [localBasis_restrict_measure D hD S t] at hi''
  exact ((measurableEmbedding_prod_mk_right (1:Γ)).comp (measurableEmbedding_prod_mk_right t)).integrable_map_iff.mp hi''

section Conjugation
variable {H K:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (U:H≃ₗᵢ[ℂ]K)
lemma conjugate_star (A:H→L[ℂ]H) : conjugateOperator U (star A)=star (conjugateOperator U A) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  change ⟪y,U (ContinuousLinearMap.adjoint A (U.symm x))⟫_ℂ =
    ⟪y,ContinuousLinearMap.adjoint (conjugateOperator U A) x⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪y,U (ContinuousLinearMap.adjoint A (U.symm x))⟫_ℂ=⟪U (A (U.symm y)),x⟫_ℂ
  calc
    _=⟪U.symm y,ContinuousLinearMap.adjoint A (U.symm x)⟫_ℂ := by
      rw [←U.inner_map_map (U.symm y) (ContinuousLinearMap.adjoint A (U.symm x)),LinearIsometryEquiv.apply_symm_apply]
    _=⟪A (U.symm y),U.symm x⟫_ℂ:=ContinuousLinearMap.adjoint_inner_right _ _ _
    _=_:=by rw [←U.inner_map_map (A (U.symm y)) (U.symm x),LinearIsometryEquiv.apply_symm_apply]
end Conjugation

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

include ρ hDX hU hdis in
lemma tensorVN_star_mem (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    star T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  rw [←actual_VN_tensor_bicommutant ρ D hD hDX hU hdis] at hT ⊢
  obtain ⟨A,hA,rfl⟩:=hT
  exact ⟨star A,star_mem hA,conjugate_star _ _⟩

end
end R407
