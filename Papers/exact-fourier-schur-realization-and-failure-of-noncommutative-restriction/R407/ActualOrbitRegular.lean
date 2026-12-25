import R407.ActualOrbitHilbert
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g=>(continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩
local instance : MeasurableMul Γ := ⟨fun _=>measurable_of_countable _,fun _=>measurable_of_countable _⟩

variable (D:Set (RealMat d)) (hD:MeasurableSet D) (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

lemma actualOrbitHilbertEquiv_ae (f:HaarHilbert (actualHaar ρ)) :
    (actualOrbitHilbertEquiv ρ D hD hDX hU hdis f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>actualGroupPartialFourier ρ f (fullOrbitCoords ρ D p) :=
  lpPullbackEmbedding_ae (fullOrbitCoords ρ D) (fullOrbitCoords_embedding ρ D hD hDX hU)
    (fullOrbitCoords_measurePreserving ρ D hD hdis) (actualGroupPartialFourier ρ f)

def orbitShiftMap (g:Γ) (p:(D×Γ)×Γ) : (D×Γ)×Γ :=
  ((p.1.1,g⁻¹*p.1.2),p.2)

include hD in
lemma orbitShiftMap_preserving (g:Γ) :
    MeasurePreserving (orbitShiftMap D g) (orbitProductMeasure (Γ:=Γ) D) (orbitProductMeasure (Γ:=Γ) D) := by
  letI : SigmaFinite (orbitDomainMeasure D) := by
    unfold orbitDomainMeasure
    refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
    · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
    · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]
  exact ((MeasurePreserving.id (orbitDomainMeasure D)).prod
    (measurePreserving_mul_left Measure.count g⁻¹)).prod (MeasurePreserving.id Measure.count)

lemma actual_fullOrbitCovariance (v:RealMat d) (g:Γ) (f:HaarHilbert (actualHaar ρ)) :
    (actualOrbitHilbertEquiv ρ D hD hDX hU hdis
      (regularOp (actualHaar ρ) (actualGPair ρ v g) f):(D×Γ)×Γ→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>matChar v (realDualAct ρ p.1.2 p.1.1.val)*
        actualOrbitHilbertEquiv ρ D hD hDX hU hdis f (orbitShiftMap D g p) := by
  let U:=actualOrbitHilbertEquiv ρ D hD hDX hU hdis
  have h1:=actualOrbitHilbertEquiv_ae ρ D hD hDX hU hdis (regularOp (actualHaar ρ) (actualGPair ρ v g) f)
  have h2:=(fullOrbitCoords_measurePreserving ρ D hD hdis).quasiMeasurePreserving.ae
    (actual_regular_Fourier_covariance ρ v g f)
  have h3:=(orbitShiftMap_preserving D hD g).quasiMeasurePreserving.ae
    (actualOrbitHilbertEquiv_ae ρ D hD hDX hU hdis f)
  filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
  rw [hp1,hp2,hp3]
  unfold fullOrbitCoords orbitShiftMap
  simp only [←realDualAct_mul,mul_assoc]

def orbitShiftOp (g:Γ) : orbitHilbert (Γ:=Γ) D →L[ℂ] orbitHilbert (Γ:=Γ) D :=
  (Lp.compMeasurePreservingₗᵢ ℂ (orbitShiftMap D g) (orbitShiftMap_preserving D hD g) (p:=2) (E:=ℂ)).toContinuousLinearMap

lemma orbitDualCoord_measurable :
    Measurable (fun p:(D×Γ)×Γ=>realDualAct ρ p.1.2 p.1.1.val) := by
  have h : Measurable (fun p:D×Γ=>realDualAct ρ p.2 p.1.val) := by
    apply measurable_from_prod_countable
    intro g
    exact (realDualAct_measurable ρ g).comp measurable_subtype_coe
  exact h.comp measurable_fst

def orbitDiagonalCharacter (v:RealMat d) : orbitHilbert (Γ:=Γ) D →L[ℂ] orbitHilbert (Γ:=Γ) D :=
  boundedMulOp (fun p:(D×Γ)×Γ=>matChar v (realDualAct ρ p.1.2 p.1.1.val))
    ((matChar_cont v).measurable.comp (orbitDualCoord_measurable ρ D))
    (fun p=>(matChar_norm v _).le)

theorem orbitDiagonalCharacter_ae (v:RealMat d) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitDiagonalCharacter ρ D v f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>matChar v (realDualAct ρ p.1.2 p.1.1.val)*f p :=
  boundedMulOp_ae _ _ _ f

theorem orbitShiftOp_ae (g:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitShiftOp D hD g f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>f (orbitShiftMap D g p) :=
  Lp.coeFn_compMeasurePreserving _ (orbitShiftMap_preserving D hD g)

def conjugateOperator {H K:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (U:H≃ₗᵢ[ℂ]K) (A:H→L[ℂ]H) : K→L[ℂ]K :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugateRegular_eq (v:RealMat d) (g:Γ) :
    conjugateOperator (actualOrbitHilbertEquiv ρ D hD hDX hU hdis)
      (regularOp (actualHaar ρ) (actualGPair ρ v g)) =
      (orbitDiagonalCharacter ρ D v).comp (orbitShiftOp D hD g) := by
  let U:=actualOrbitHilbertEquiv ρ D hD hDX hU hdis
  ext f
  have h:=actual_fullOrbitCovariance ρ D hD hDX hU hdis v g (U.symm f)
  change (U (regularOp (actualHaar ρ) (actualGPair ρ v g) (U.symm f)):(D×Γ)×Γ→ℂ)=ᵐ[_]
    (fun p=>matChar v (realDualAct ρ p.1.2 p.1.1.val)*U (U.symm f) (orbitShiftMap D g p)) at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h,orbitDiagonalCharacter_ae ρ D v (orbitShiftOp D hD g f),orbitShiftOp_ae D hD g f] with p hp h1 h2
  change U (regularOp (actualHaar ρ) (actualGPair ρ v g) (U.symm f)) p =
    orbitDiagonalCharacter ρ D v (orbitShiftOp D hD g f) p
  rw [hp,h1,h2]

end
end R407
