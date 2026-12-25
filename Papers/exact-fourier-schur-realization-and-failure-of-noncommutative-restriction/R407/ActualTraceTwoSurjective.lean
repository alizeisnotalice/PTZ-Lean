import R407.ActualTraceTwoCore
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Projection
namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x)∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
local instance traceTwoSurjFact:Fact (1≤(2:ℝ)):=⟨by norm_num⟩

lemma actualHaarField_measurable_actual (f:HaarHilbert (actualHaar ρ))(t s:Γ):
    Measurable (fun x=>actualHaarField ρ f x t s):=
  (Lp.stronglyMeasurable (partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹))).measurable.comp (realDualAct_measurable ρ t)

lemma actualHaarField_memLp (f:HaarHilbert (actualHaar ρ))(t s:Γ):
    MemLp (fun x=>actualHaarField ρ f x t s) 2 (volume.restrict D):=by
  let a:=partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹)
  exact ((Lp.memLp a).comp_measurePreserving (betaAct_measurePreserving (ρ t))).mono_measure Measure.restrict_le_self

lemma actualHaar_local_inner_integral (f:HaarHilbert (actualHaar ρ))(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t s:Γ):
    ⟪orbitCellBasis D hD E hE hEf t s⁻¹,actualOrbitHilbertEquiv ρ D hD hDX hU hdis f⟫_ℂ=
      ∫x in E,actualHaarField ρ f x t s∂volume.restrict D:=by
  rw [L2.inner_def]
  have hEq:(∫p,⟪orbitCellBasis D hD E hE hEf t s⁻¹ p,
      actualOrbitHilbertEquiv ρ D hD hDX hU hdis f p⟫_ℂ∂orbitProductMeasure D)=
      ∫p:((D×Γ)×Γ),if p.1.1.val∈E∧p.1.2=t∧p.2=s⁻¹ then actualHaarField ρ f p.1.1.val t s else 0∂orbitProductMeasure D:=by
    apply integral_congr_ae
    filter_upwards [orbitCellBasis_ae D hD E hE hEf t s⁻¹,actualOrbitField_ae D hD ρ hDX hU hdis f] with x hx1 hx2
    rw [hx1,hx2]
    unfold orbitCellSet
    by_cases hx:x.1.1.val∈E <;> by_cases ht:x.1.2=t <;> by_cases hr:x.2=s⁻¹ <;> simp [hx,ht,hr]
  rw [hEq,orbitCellIntegral_eq D hD E hE t s⁻¹ (fun x:D=>actualHaarField ρ f x.val t s)
    ((actualHaarField_measurable_actual ρ f t s).comp measurable_subtype_coe)]
  exact (orbitDomain_subtype_preserving D hD).setIntegral_preimage_emb (MeasurableEmbedding.subtype_coe hD) (fun x:RealMat d=>actualHaarField ρ f x t s) E

lemma actualHaarCellBasis_from_simple (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t s:Γ):
    ∃q:FiniteCoreSimple (Γ:=Γ) D,actualOrbitHilbertEquiv ρ D hD hDX hU hdis
      (actualHaarCoreMap ρ D hD e he hdis q)=orbitCellBasis D hD E hE hEf t s⁻¹:=by
  let F:Finset Γ:={t,s}
  let i:F:=⟨t,by simp [F]⟩
  let j:F:=⟨s,by simp [F]⟩
  let A:Matrix F F ℂ:=fun u v=>if u=i∧v=j then 1 else 0
  let q:=indicatorMatrixCore D hD E hE hEf F A
  refine ⟨q,?_⟩
  have hcore (u v:Γ):matrixToCore F A (u,v)=if u=t∧v=s then 1 else 0:=by
    unfold matrixToCore
    rw [Finsupp.onFinset_apply]
    by_cases h:u∈F∧v∈F
    · rw [dif_pos h]
      simp [A,i,j,Subtype.ext_iff]
    · rw [dif_neg h]
      have hh:¬(u=t∧v=s):=fun hz=>h ⟨by simp [F,hz.1],by simp [F,hz.2]⟩
      rw [if_neg hh]
  apply Lp.ext
  filter_upwards [actualOrbitField_on_simple D hD ρ hDX hU hdis e he q,orbitCellBasis_ae D hD E hE hEf t s⁻¹] with x hx1 hx2
  rw [hx1,hx2]
  unfold q
  change (indicatorMatrixCore D hD E hE hEf F A).val x.1.1 (x.1.2,x.2⁻¹)=_
  rw [indicatorMatrixCore_apply]
  unfold orbitCellSet
  by_cases hx:x.1.1.val∈E <;> by_cases ht:x.1.2=t <;> by_cases hr:x.2=s⁻¹
  all_goals simp [hx,ht,hr,hcore,inv_eq_iff_eq_inv]

include hDX hU in
/-- The actual Haar L² space is precisely the completion of the true
bounded finite trace-two core. Prove surjectivity by localization over
arbitrary finite-measure cells, which separate every countable matrix
entry of a vector orthogonal to the core. -/
theorem actualTraceTwoHaarIso_surjective:Surjective (actualTraceTwoHaarIso D hD ρ hdis e he):=by
  let J:=actualTraceTwoHaarIso D hD ρ hdis e he
  let K:=LinearMap.range J.toLinearMap
  have hK:IsClosed (K:Set (HaarHilbert (actualHaar ρ))):=J.isometry.isClosedEmbedding.isClosed_range
  letI:CompleteSpace K:=hK.completeSpace_coe
  have horth:Kᗮ=⊥:=by
    apply le_antisymm ?_ bot_le
    intro f hf
    have hfzero:f=0:=by
      have hin:=actualHaarField_injective_ae ρ D hdis
      apply hin
      intro t s
      let b:=fun x:RealMat d=>actualHaarField ρ f x t s
      have hb:=actualHaarField_memLp D ρ f t s
      let B:=hb.toLp b
      have hB:(B:RealMat d→ℂ)=ᵐ[volume.restrict D] b:=hb.coeFn_toLp
      have hz (E:Set (RealMat d))(hE:MeasurableSet E)(hEf: (volume.restrict D) E<∞):
          ∫x in E,b x∂volume.restrict D=0:=by
        let S:=E∩D
        have hS:MeasurableSet S:=hE.inter hD
        have hSf:volume S<∞:=by rw [←Measure.restrict_apply hE];exact hEf
        obtain ⟨q,hq⟩:=actualHaarCellBasis_from_simple D hD ρ hDX hU hdis e he S hS hSf t s
        have hk:actualHaarCoreMap ρ D hD e he hdis q∈K:=⟨actualTraceSimpleCompletionMap D hD 2 q,actualTraceTwoHaarIso_on_simple D hD ρ hdis e he q⟩
        have hinner:⟪actualHaarCoreMap ρ D hD e he hdis q,f⟫_ℂ=0:=(K.mem_orthogonal f).mp hf _ hk
        have hh:⟪orbitCellBasis D hD S hS hSf t s⁻¹,actualOrbitHilbertEquiv ρ D hD hDX hU hdis f⟫_ℂ=0:=by
          rw [←hq,LinearIsometryEquiv.inner_map_map,hinner]
        rw [actualHaar_local_inner_integral] at hh
        have hmeas:(volume.restrict D).restrict E=(volume.restrict D).restrict S:=by
          simp only [Measure.restrict_restrict hE,Measure.restrict_restrict hS,S,inter_assoc,inter_self]
        rw [hmeas]
        exact hh
      have hB0:B=ᵐ[volume.restrict D] (0:RealMat d→ℂ):=by
        apply Lp.ae_eq_zero_of_forall_setIntegral_eq_zero B (by norm_num) (by norm_num)
        · intro E hE hEf
          letI:IsFiniteMeasure ((volume.restrict D).restrict E):=⟨by rw [Measure.restrict_apply_univ];exact hEf⟩
          exact MemLp.integrable (by norm_num) ((Lp.memLp B).mono_measure Measure.restrict_le_self)
        · intro E hE hEf
          rw [integral_congr_ae (ae_mono Measure.restrict_le_self hB)]
          exact hz E hE hEf
      have hb0:b=ᵐ[volume.restrict D] (0:RealMat d→ℂ):=hB.symm.trans hB0
      have hzero:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D))
        (actualHaarField_smul ρ (0:ℂ) f t s)
      filter_upwards [hb0,hzero] with x hx hy
      change actualHaarField ρ f x t s=actualHaarField ρ 0 x t s
      change actualHaarField ρ f x t s=0 at hx
      have hz:actualHaarField ρ (0:HaarHilbert (actualHaar ρ)) x t s=0:=by
        simpa only [zero_smul,zero_mul] using hy
      exact hx.trans hz.symm
    simpa only [hfzero] using (Submodule.zero_mem (⊥:Submodule ℂ (HaarHilbert (actualHaar ρ)))) 
  have htop:K=⊤:=Submodule.orthogonal_eq_bot_iff.mp horth
  intro f
  have hf:f∈K:=by rw [htop];trivial
  exact hf

def actualTraceTwoHaarEquiv:ActualTraceLpCompletion (Γ:=Γ) D hD 2≃ₗᵢ[ℂ]HaarHilbert (actualHaar ρ):=
  LinearIsometryEquiv.ofSurjective (actualTraceTwoHaarIso D hD ρ hdis e he) (actualTraceTwoHaarIso_surjective D hD ρ hDX hU hdis e he)

end
end R407
