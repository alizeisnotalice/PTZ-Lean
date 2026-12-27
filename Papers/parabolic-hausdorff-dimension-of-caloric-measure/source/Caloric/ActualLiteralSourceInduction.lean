import Caloric.ActualLiteralPhysicalStage
import Caloric.ActualListSourceScale
import Caloric.ActualRenewalStaticBaseRay

/-! Actual full physical finite-level q-energy induction at the
source dyadic scales, including the true static right pole.
Only the actual uniform L8 bound and scalar budget remain
explicit at this generic receiver. Fixed-row instances consume
their actual primary verifications. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 2200000

theorem actual_single_label_group_energy {W E:Type*}
    [MeasurableSpace W][MeasurableSpace E][Countable E][MeasurableSingletonClass E][Subsingleton E]
    (κ:Kernel W (ℝ×E))[IsFiniteKernel κ](w:W)(e:E)
    (f:ℝ→ℝ≥0∞)(hf:Measurable f)(hLaw:κ.fst w=(volume:Measure ℝ).withDensity f)(q:ℝ):
    actualGroupTimeEnergy κ w q=∫⁻t,f t^q∂volume:=by
  have hAC:κ.fst w≪(volume:Measure ℝ):=by rw [hLaw];exact withDensity_absolutelyContinuous _ _
  have hE:({e}:Set E)=univ:=by ext x;simp [Subsingleton.elim x e]
  have hK:actualLabelTimeKernel κ e w=κ.fst w:=by
    rw [actualLabelTimeKernel_apply,hE,univ_prod_univ,Measure.restrict_univ,Kernel.fst_apply]
  let g:ℝ→ℝ≥0∞:=fun t=>actualLabelTimeDensity κ (w,t,e)
  have hg:Measurable g:=(actualLabelTimeDensity_measurable κ).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hD:volume.withDensity g=volume.withDensity f:=
    (actualLabelTimeDensity_slice κ w hAC e).symm.trans (hK.trans hLaw)
  have heq: g=ᵐ[volume]f:=(withDensity_eq_iff_of_sigmaFinite hg.aemeasurable hf.aemeasurable).mp hD
  let V:ℝ×E→ℝ≥0∞:=fun z=>(actualLabelTimeDensity κ (w,z))^q
  have hV:Measurable V:=((actualLabelTimeDensity_measurable κ).comp (measurable_const.prodMk measurable_id)).pow_const q
  change (∫⁻z,V z∂(volume:Measure ℝ).prod (Measure.count:Measure E))=_
  rw [lintegral_prod_symm' _ hV,show (Measure.count:Measure E)=Measure.dirac e from Subsingleton.count_eq_dirac e,
    lintegral_dirac]
  exact lintegral_congr_ae (heq.mono (fun t ht=>congrArg (fun a:ℝ≥0∞=>a^q) ht))

def literalSourceStageKernel (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](n:ℕ):
    Kernel (RenewalFamily n) (ℝ×ℝ):=
  actualLiteralStageKernel (B:=2*sourceListK M) (by have:=sourceListK_ge16 hM;omega)
    (by norm_num:0<(1:ℝ≥0))
    (renewalPhysicalCantor_compact (sourceListRho_bounds hM).1.le
      (by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith)).isClosed η n

instance (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](n:ℕ):
    IsFiniteKernel (literalSourceStageKernel M hM η n):=by unfold literalSourceStageKernel;infer_instance

def literalSourceStageEnergy (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](n:ℕ)(q:ℝ):ℝ≥0∞:=
  ∫⁻w,actualGroupTimeEnergy (actualLocationLabelKernel (literalSourceStageKernel M hM η n)
    (renewalPhysicalCantorLabel (k:=n) (contractRho M)
      (renewalYoungestLength (2*sourceListK M) 1 (n-1)))) w q ∂renewalEnvironment n

theorem actualLiteralSourceBase {M:ℕ}(hM:19≤M){q:ℝ}(hq:1≤q)(hq2:q≤2):
    (∀ᵐw∂renewalEnvironment 0,(literalSourceStageKernel M hM (Measure.dirac renewalRightPole) 0 w).fst
        ≪(volume:Measure ℝ))∧
      literalSourceStageEnergy M hM (Measure.dirac renewalRightPole) 0 q≤4:=by
  obtain ⟨hρ,hSmall,hSep⟩:=sourceListRho_bounds hM
  have hρ3:contractRho M≤1/3:=by norm_num at hSmall;linarith
  have hρ1:contractRho M<1:=by linarith
  let C:=renewalPhysicalCantor (contractRho M)
  let hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  let κ:=literalSourceStageKernel M hM (Measure.dirac renewalRightPole) 0
  let d:=renewalYoungestLength (2*sourceListK M) 1 0
  let L:=actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=0) (contractRho M) d)
  let f:ℝ→ℝ≥0∞:=fun t=>ENNReal.ofReal (rayDensity 1 t)
  have hBase:=actualRenewalBase_density_energy hρ.le hρ1 hq hq2
  have hLaw(w:RenewalFamily 0):(κ w).fst=volume.withDensity f:=by
    change (actualStaticBaseScalar hC (Measure.dirac renewalRightPole)).fst=_
    exact hBase.1
  have hAC(w:RenewalFamily 0):(κ w).fst≪(volume:Measure ℝ):=by rw [hLaw];exact withDensity_absolutelyContinuous _ _
  refine ⟨ae_of_all _ hAC,?_⟩
  have hf:Measurable f:=ENNReal.measurable_ofReal.comp (rayDensity_measurable 1)
  have hL(w:RenewalFamily 0): L.fst w=volume.withDensity f:=by
    rw [actualLocationLabelKernel_time_marginal _ _
      (renewalPhysicalCantorLabel_measurable hρ hρ3 d) w,Kernel.fst_apply]
    exact hLaw w
  have hE(w:RenewalFamily 0):actualGroupTimeEnergy L w q≤4:=
    (actual_single_label_group_energy L w (fun j=>Fin.elim0 j) f hf (hL w) q).le.trans hBase.2
  unfold literalSourceStageEnergy
  change (∫⁻w,actualGroupTimeEnergy L w q∂renewalEnvironment 0)≤_
  exact (lintegral_mono hE).trans_eq (by simp)

theorem actualLiteralSource_all_stages {M:ℕ}(hM:19≤M)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    {θ u:ℝ}(hθ0:0<θ)(hθ1:θ≤1/4)(hu:0<u)(hu1:u<1)(hEq:1/(1+θ)=u+(1-u)/(3/2))
    {b c:ℝ≥0∞}(hc:c≤1)
    (hTV:∀n (i:Fin (n+1)→Bool)(s:RenewalReleaseState),s.2∈actualSpatialGroup (contractRho M) i→
      (∫⁻w,signedMeasureTV
        (actualNormalizedCompactOutput (sourceListRho_bounds hM).1
          (by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith) ((i,s),w))
        (actualNormalizedIsolatedOutput (contractRho M) ((i,s),w))∂renewalClockMeasure)≤b)
    (hBudget:∀n,ENNReal.ofReal (literalPairFactor θ)+b^u*(ENNReal.ofReal ((2:ℝ)^101))^(1-u)+
      (∑i:Fin n,literalPhysicalCorrectionCoefficient (2*sourceListK M) n i.val u)≤c)
    (hAC0:∀ᵐw∂renewalEnvironment 0,(literalSourceStageKernel M hM η 0 w).fst≪(volume:Measure ℝ))
    (hE0:literalSourceStageEnergy M hM η 0 (1+θ)≠⊤):
    ∀n,(∀ᵐw∂renewalEnvironment n,(literalSourceStageKernel M hM η n w).fst≪(volume:Measure ℝ))∧
      literalSourceStageEnergy M hM η n (1+θ)≠⊤∧
      literalSourceStageEnergy M hM η n (1+θ)≤c^n*literalSourceStageEnergy M hM η 0 (1+θ):=by
  obtain ⟨hρ,hSmall,hSep⟩:=sourceListRho_bounds hM
  have hK:=sourceListK_ge16 hM
  have hRoot(n:ℕ):√(renewalYoungestLength (2*sourceListK M) 1 n:ℝ)=(contractRho M)^n:=by
    rw [sourceListB_eq (by omega:1≤M)]
    exact renewalSourceYoungestSqrt M n
  let P(n:ℕ):Prop:=∀ᵐw∂renewalEnvironment n,(literalSourceStageKernel M hM η n w).fst≪(volume:Measure ℝ)
  let E(n:ℕ):ℝ≥0∞:=literalSourceStageEnergy M hM η n (1+θ)
  apply actual_positive_stage_induction P E hc hAC0 hE0
  intro n hn hnF
  have h:=actualLiteralPhysical_stage (n:=n) (k:=n) hK (by norm_num:0<(1:ℝ≥0))
    hρ hSmall hSep (hRoot (n-1)) (hRoot n) η w₀ hθ0 hθ1 hu hu1 hEq hn hc (hTV n) (hBudget n)
  change P (n+1)∧E (n+1)≤c*E n
  exact h

end Caloric.Actual
