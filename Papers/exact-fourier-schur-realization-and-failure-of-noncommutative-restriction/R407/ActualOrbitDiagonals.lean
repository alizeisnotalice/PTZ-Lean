import R407.ActualDiagonalGeneration
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

section Conjugate
variable {H K:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
variable (U:H≃ₗᵢ[ℂ]K)
lemma conjugate_comp (A B:H→L[ℂ]H) :
    conjugateOperator U (A.comp B)=(conjugateOperator U A).comp (conjugateOperator U B) := by
  apply ContinuousLinearMap.ext
  intro x
  change U (A (B (U.symm x))) = U (A (U.symm (U (B (U.symm x)))))
  rw [LinearIsometryEquiv.symm_apply_apply]
lemma conjugate_symm (A:K→L[ℂ]K) :
    conjugateOperator U (conjugateOperator U.symm A)=A := by
  apply ContinuousLinearMap.ext
  intro x
  change U (U.symm (A (U (U.symm x))))=A x
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
lemma conjugate_injective : Injective (conjugateOperator U) := by
  intro A B h
  have h':=congrArg (conjugateOperator U.symm) h
  have hA : conjugateOperator U.symm (conjugateOperator U A)=A:=conjugate_symm U.symm A
  have hB : conjugateOperator U.symm (conjugateOperator U B)=B:=conjugate_symm U.symm B
  rwa [hA,hB] at h'
end Conjugate

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D) (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

def orbitDiagonal (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C) :
    orbitHilbert (Γ:=Γ) D →L[ℂ] orbitHilbert (Γ:=Γ) D :=
  boundedMulOp (b ∘ Prod.fst) (hb.comp measurable_fst) (fun p=>hC p.1)
lemma orbitDiagonal_ae (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C)
    (f:orbitHilbert (Γ:=Γ) D) :
    (orbitDiagonal D b hb hC f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>b p.1*f p :=
  boundedMulOp_ae _ _ _ f

def orbitBase (p:D×Γ) : RealMat d := realDualAct ρ p.2 p.1.val

lemma orbitBase_measurable : Measurable (orbitBase ρ D) :=
  measurable_from_prod_countable (fun g=>(realDualAct_measurable ρ g).comp measurable_subtype_coe)

include hD hDX hU in
lemma orbitBase_embedding : MeasurableEmbedding (orbitBase ρ D) := by
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  letI : StandardBorelSpace D := hD.standardBorel
  apply (orbitBase_measurable ρ D).measurableEmbedding
  intro p q hpq
  have hU' : ∀x∈nonsingular d,∃! p:D×Γ,orbitMap (dualRep ρ) D p=x:=by simpa only [orbitMap,dualRep_act_eq] using hU
  apply (orbitMap_bijective (dualRep ρ) D hDX hU').1
  apply Subtype.ext
  simpa only [orbitMap,dualRep_act_eq] using hpq

def orbitFrequencyEquiv : FreqH d Γ ≃ₗᵢ[ℂ] orbitHilbert (Γ:=Γ) D :=
  lpPullbackEmbedding (fullOrbitCoords ρ D) (fullOrbitCoords_embedding ρ D hD hDX hU)
    (fullOrbitCoords_measurePreserving ρ D hD hdis)

lemma orbitFrequencyEquiv_ae (f:FreqH d Γ) :
    (orbitFrequencyEquiv ρ D hD hDX hU hdis f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>f (fullOrbitCoords ρ D p) :=
  lpPullbackEmbedding_ae _ (fullOrbitCoords_embedding ρ D hD hDX hU) _ _

theorem conjugateFreqDiagonal (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C) :
    conjugateOperator (orbitFrequencyEquiv ρ D hD hDX hU hdis) (freqDiagonal b hb hC) =
    orbitDiagonal D (b ∘ orbitBase ρ D) (hb.comp (orbitBase_measurable ρ D)) (fun p=>hC _) := by
  let U:=orbitFrequencyEquiv ρ D hD hDX hU hdis
  ext f
  have h1:=orbitFrequencyEquiv_ae ρ D hD hDX hU hdis (freqDiagonal b hb hC (U.symm f))
  have h2:=(fullOrbitCoords_measurePreserving ρ D hD hdis).quasiMeasurePreserving.ae (freqDiagonal_ae b hb hC (U.symm f))
  have h3:=orbitFrequencyEquiv_ae ρ D hD hDX hU hdis (U.symm f)
  change (U (U.symm f):(D×Γ)×Γ→ℂ)=ᵐ[_] _ at h3
  rw [LinearIsometryEquiv.apply_symm_apply] at h3
  have h4:=orbitDiagonal_ae D (b ∘ orbitBase ρ D) (hb.comp (orbitBase_measurable ρ D)) (fun p=>hC _) f
  filter_upwards [h1,h2,h3,h4] with p hp1 hp2 hp3 hp4
  change U (freqDiagonal b hb hC (U.symm f)) p = _
  rw [hp1,hp2,hp4,←hp3]
  rfl

theorem conjugateFreqChar (v:RealMat d) :
    conjugateOperator (orbitFrequencyEquiv ρ D hD hDX hU hdis) (freqCharOp v) =
      orbitDiagonalCharacter ρ D v :=
  conjugateFreqDiagonal ρ D hD hDX hU hdis (matChar v) (matChar_cont v).measurable (fun ξ=>(matChar_norm v ξ).le)

include hD hDX hU hdis
/-- Exact all-diagonal generation in the actual orbit Hilbert coordinates. -/
theorem orbit_characters_generate_diagonals
    (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:∀v:RealMat d,T.comp (orbitDiagonalCharacter ρ D v)=(orbitDiagonalCharacter ρ D v).comp T)
    (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC0:0≤C) (hC:∀p,‖b p‖≤C) :
    T.comp (orbitDiagonal D b hb hC)=(orbitDiagonal D b hb hC).comp T := by
  let U:=orbitFrequencyEquiv ρ D hD hDX hU hdis
  let S:=conjugateOperator U.symm T
  have hInv:conjugateOperator U S=T:=conjugate_symm U T
  have hS:∀v:RealMat d,S.comp (freqCharOp v)=(freqCharOp v).comp S := by
    intro v
    apply conjugate_injective U
    rw [conjugate_comp,conjugate_comp,hInv,conjugateFreqChar ρ D hD hDX hU hdis,hT]
  let O:=orbitBase ρ D
  have he:=orbitBase_embedding ρ D hD hDX hU
  let b':RealMat d→ℂ:=Function.extend O b (fun _=>0)
  have hb':Measurable b':=he.measurable_extend hb measurable_const
  have hC' : ∀x,‖b' x‖≤C := by
    intro x
    by_cases hx:x∈Set.range O
    · obtain ⟨p,rfl⟩:=hx
      change ‖Function.extend O b (fun _=>0) (O p)‖≤C
      rw [he.injective.extend_apply]
      exact hC p
    · change ‖Function.extend O b (fun _=>0) x‖≤C
      rw [Function.extend_apply' _ _ _ hx,norm_zero]
      exact hC0
  have hB : b' ∘ orbitBase ρ D=b:=Function.extend_comp he.injective _ _
  have hcomm := characters_generate_diagonals S hS b' hb' hC'
  have h:=congrArg (conjugateOperator U) hcomm
  rw [conjugate_comp,conjugate_comp,hInv,conjugateFreqDiagonal ρ D hD hDX hU hdis] at h
  have hdiag (B B':D×Γ→ℂ) (hBB:B=B') (h1:Measurable B) (h2:Measurable B')
      (h3:∀p,‖B p‖≤C) (h4:∀p,‖B' p‖≤C) :
      orbitDiagonal D B h1 h3=orbitDiagonal D B' h2 h4 := by subst B'; rfl
  rw [hdiag _ b hB _ hb _ hC] at h
  exact h

end
end R407
