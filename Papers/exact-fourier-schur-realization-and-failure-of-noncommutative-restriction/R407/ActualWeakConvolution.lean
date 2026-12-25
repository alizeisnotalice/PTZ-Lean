import R407.ActualTraceSquare
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)

lemma matChar_joint_measurable :
    Measurable (fun p:RealMat d×RealMat d=>matChar p.1 p.2) := by
  have hpair : Measurable (fun p:RealMat d×RealMat d=>matPairing p.1 p.2) := by
    simp_rw [←matEuclidean_inner]
    exact continuous_inner.measurable.comp
      (((matEuclidean d).toContinuousLinearEquiv.continuous.measurable.comp measurable_fst).prodMk
       ((matEuclidean d).toContinuousLinearEquiv.continuous.measurable.comp measurable_snd))
  exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
    (measurable_const.mul hpair)).mul measurable_const)

lemma orbitDiagonal_pairing (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C)
    (u v:orbitHilbert (Γ:=Γ) D) :
    ⟪u,orbitDiagonal D b hb hC v⟫_ℂ =
      ∫ p:((D×Γ)×Γ),b p.1*(star (u p)*v p) ∂orbitProductMeasure (Γ:=Γ) D := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [orbitDiagonal_ae D b hb hC v] with p hp
  rw [RCLike.inner_apply,starRingEnd_apply,hp]
  ring

/-- Actual weak integral of one group-coordinate physical convolution
fiber. Fourier conjugation and true Fubini show that the genuine spatial
frequency representation is the integral of the conjugated regular
operators, rather than a stipulated matrix multiplier. -/
theorem actual_single_fiber_weak_convolution
    (f:RealMat d→ℂ) (hf:Integrable f) (hfm:Measurable f)
    (a:RealMat d→ℂ) (ha:Measurable a) {C:ℝ} (hC:∀ξ,‖a ξ‖≤C)
    (haF:∀ξ,a ξ=matFourierIntegral f ξ)
    (g:Γ) (u v:orbitHilbert (Γ:=Γ) D) :
    ⟪u,(orbitDiagonal D (a ∘ orbitBase ρ D) (ha.comp (orbitBase_measurable ρ D))
        (fun p=>hC _) (orbitShiftOp D hD g v))⟫_ℂ =
    ∫w:RealMat d,f w*⟪u,orbitDiagonalCharacter ρ D w (orbitShiftOp D hD g v)⟫_ℂ := by
  letI : SigmaFinite (orbitDomainMeasure D) := by
    unfold orbitDomainMeasure
    refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
    · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
    · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]
  let Z:=orbitProductMeasure (Γ:=Γ) D
  haveI : SigmaFinite Z := by unfold Z orbitProductMeasure;infer_instance
  let v':=orbitShiftOp D hD g v
  let J:((D×Γ)×Γ)→ℂ:=fun p=>star (u p)*v' p
  have hJ:Integrable J Z := by
    simpa only [J,RCLike.inner_apply,starRingEnd_apply,mul_comm] using L2.integrable_inner (𝕜:=ℂ) u v'
  have hJm:Measurable J:=(continuous_star.measurable.comp (Lp.stronglyMeasurable u).measurable).mul
    (Lp.stronglyMeasurable v').measurable
  let K:RealMat d×((D×Γ)×Γ)→ℂ:=fun p=>f p.1*matChar p.1 (orbitBase ρ D p.2.1)*J p.2
  have hKm:Measurable K := by
    exact ((hfm.comp measurable_fst).mul ((matChar_joint_measurable (d:=d)).comp
      (measurable_fst.prodMk ((orbitBase_measurable ρ D).comp measurable_snd.fst)))).mul (hJm.comp measurable_snd)
  have hK:Integrable K (volume.prod Z) := by
    apply (hf.norm.mul_prod hJ.norm).mono' hKm.aestronglyMeasurable
    filter_upwards with p
    change ‖f p.1*matChar p.1 (orbitBase ρ D p.2.1)*J p.2‖≤‖f p.1‖*‖J p.2‖
    rw [norm_mul,norm_mul,matChar_norm,mul_one]
  have hp:=integral_prod_symm K hK
  have hw:=integral_prod K hK
  have hL:(∫w:RealMat d,f w*⟪u,orbitDiagonalCharacter ρ D w v'⟫_ℂ)=∫ p,K p ∂volume.prod Z := by
    rw [hw]
    apply integral_congr_ae
    filter_upwards with w
    have hDg:=orbitDiagonal_pairing D (matChar w ∘ orbitBase ρ D)
      ((matChar_cont w).measurable.comp (orbitBase_measurable ρ D)) (fun p=>(matChar_norm w _).le) u v'
    change ⟪u,orbitDiagonalCharacter ρ D w v'⟫_ℂ = _ at hDg
    rw [hDg,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    unfold K J
    change f w*(matChar w (orbitBase ρ D p.1)*(star (u p)*v' p))=
      f w*matChar w (orbitBase ρ D p.1)*(star (u p)*v' p)
    ring
  have hR:⟪u,orbitDiagonal D (a ∘ orbitBase ρ D) (ha.comp (orbitBase_measurable ρ D))
        (fun p=>hC _) v'⟫_ℂ=∫ p,K p ∂volume.prod Z := by
    rw [orbitDiagonal_pairing, hp]
    apply integral_congr_ae
    filter_upwards with p
    change a (orbitBase ρ D p.1)*J p =
      ∫ w:RealMat d,f w*matChar w (orbitBase ρ D p.1)*J p
    rw [integral_mul_const,haF]
    unfold matFourierIntegral
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    unfold matChar
    exact mul_comm _ _
  exact hR.trans hL.symm

variable (a:Γ→RealMat d→ℂ) (ha:∀g,Measurable (a g)) (C:Γ→ℝ) (hC:∀g x,‖a g x‖≤C g)

/-- Every finite group-frequency field operator really belongs to the
spatial VN algebra already identified by the actual group regular action. -/
theorem finiteOrbitOp_mem_tensor (F:Finset Γ) :
    finiteOrbitOp ρ D hD a ha C hC F ∈ Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  apply Set.mem_centralizer_iff.mpr
  intro T hT
  unfold finiteOrbitOp
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g hg
  have hc:0≤C g:=(norm_nonneg (a g 0)).trans (hC g 0)
  have hDg:=tensor_commutes_diagonal D hD T hT (a g ∘ orbitBase ρ D)
      ((ha g).comp (orbitBase_measurable ρ D)) hc (fun p=>hC g _)
  have hS:=tensor_commutes_shift D hD T hT g
  change T.comp ((orbitDiagonal D (a g ∘ orbitBase ρ D)
    ((ha g).comp (orbitBase_measurable ρ D)) (fun p=>hC g _)).comp (orbitShiftOp D hD g))=_
  rw [←ContinuousLinearMap.comp_assoc,hDg,ContinuousLinearMap.comp_assoc,hS,←ContinuousLinearMap.comp_assoc]
  rfl

variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g=>(continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩

def finiteHaarConvolution (F:Finset Γ) : HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ) :=
  conjugateOperator (actualOrbitHilbertEquiv ρ D hD hDX hU hdis).symm (finiteOrbitOp ρ D hD a ha C hC F)

theorem finiteHaarConvolution_mem_VN (F:Finset Γ) :
    finiteHaarConvolution ρ D hD a ha C hC hDX hU hdis F ∈ actualAmbientVN ρ := by
  let U:=actualOrbitHilbertEquiv ρ D hD hDX hU hdis
  have h:=finiteOrbitOp_mem_tensor ρ D hD a ha C hC F
  rw [←actual_VN_tensor_bicommutant ρ D hD hDX hU hdis] at h
  obtain ⟨T,hT,he⟩:=h
  have h' := congrArg (conjugateOperator U.symm) he
  have hh:conjugateOperator U.symm (conjugateOperator U T)=T:=conjugate_symm U.symm T
  rw [hh] at h'
  change T=finiteHaarConvolution ρ D hD a ha C hC hDX hU hdis F at h'
  exact h' ▸ hT

/-- Actual weak regular-convolution identity on the physical Haar Hilbert
space for every integrable finite-label family with its true Fourier
coefficients. This ties the exact spatial tensor proof to actual left
convolution, and not a stipulated operator interpretation of the entries. -/
theorem actual_finite_weak_convolution (F:Finset Γ)
    (f:Γ→RealMat d→ℂ) (hf:∀g∈F,Integrable (f g)) (hfm:∀g∈F,Measurable (f g))
    (haF:∀g∈F,∀ξ,a g ξ=matFourierIntegral (f g) ξ)
    (u v:HaarHilbert (actualHaar ρ)) :
    ⟪u,finiteHaarConvolution ρ D hD a ha C hC hDX hU hdis F v⟫_ℂ =
      ∑g∈F,∫w:RealMat d,f g w*⟪u,regularOp (actualHaar ρ) (actualGPair ρ w g) v⟫_ℂ := by
  let U:=actualOrbitHilbertEquiv ρ D hD hDX hU hdis
  change ⟪u,U.symm (finiteOrbitOp ρ D hD a ha C hC F (U v))⟫_ℂ=_
  rw [←U.inner_map_map,LinearIsometryEquiv.apply_symm_apply]
  unfold finiteOrbitOp
  rw [ContinuousLinearMap.sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [ContinuousLinearMap.comp_apply]
  rw [actual_single_fiber_weak_convolution ρ D hD (f g) (hf g hg) (hfm g hg)
    (a g) (ha g) (hC g) (haF g hg) g (U u) (U v)]
  apply integral_congr_ae
  filter_upwards with w
  have he:=conjugateRegular_eq ρ D hD hDX hU hdis w g
  have he' := congrArg (fun A:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>A (U v)) he
  change U (regularOp (actualHaar ρ) (actualGPair ρ w g) (U.symm (U v))) =
    orbitDiagonalCharacter ρ D w (orbitShiftOp D hD g (U v)) at he'
  rw [LinearIsometryEquiv.symm_apply_apply] at he'
  rw [←he',U.inner_map_map]

end
end R407
