import Caloric.ActualLiteralStageLocationBridge
import Caloric.ActualRenewalCorrectionInterpolation
import Caloric.ActualRenewalIsolatedFamilyEnergy

/-! All original older positive corrections use the literal
canonical past-adapted prior density/location, not external
operator hypotheses. The physical row-column and L9 bounds
already proved for arbitrary adapted inputs become literal at
every stage. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 2000000

theorem actualLiteralCorrection_component {n k K₀:ℕ}(hK₀:16≤K₀)
    {a:ℝ≥0}(ha:0<a){ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    {D:ℝ≥0}(hD:√(D:ℝ)=ρ^(k-1))
    (hd:√(renewalYoungestLength (2*K₀) a n:ℝ)=ρ^k)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    {q u:ℝ}(hq:1<q)(hu:0<u)(hu1:u<1)(hEq:1/q=u+(1-u)/(3/2))
    (hAC:∀ᵐw∂renewalEnvironment n,
      (actualLiteralStageKernel (by omega:0<2*K₀) ha
        (renewalPhysicalCantor_compact hρ.le (by have h:=hSmall;norm_num at h;linarith)).isClosed η n w).fst
          ≪(volume:Measure ℝ))
    (i:Fin n):
    let B:=2*K₀
    let hB:0<B:=by omega
    let hρ1:ρ<1:=by have h:=hSmall;norm_num at h;linarith
    let d:=renewalYoungestLength B a n
    let C:=renewalPhysicalCantor ρ
    let hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
    let K(e:Fin (k+1)→Bool):=actualLiteralStageLocation (n:=n) hB ha hρ hρ1 hC η e
    let f:=actualLiteralOldDensity (n:=n) (k:=k+1) hB ha hρ hρ1 hC η w₀
    let κ:=actualLiteralStageKernel hB ha hC η n
    let ν:Measure (RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))):=
      (renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod Measure.count)
    let E:=∫⁻w,actualGroupTimeEnergy (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k) ρ D)) w q
      ∂renewalEnvironment n
    let R:=renewalProjectedCorrection (B:=B) a ρ K C (renewalLiteralRep ρ) i.castSucc
    let L:=√(normalizedListScale B (n-i.val+1):ℝ)
    let B1:=ENNReal.ofReal ((3/(27*65537):ℝ)*(65537*√(((B:ℕ):ℝ)⁻¹))^(n-i.val))
    let Bp:=ENNReal.ofReal (2^100*L^4)
    ∃g:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞,Measurable g∧
      actualWeightedJointOutput R f=ν.withDensity g∧
      actualPositiveNorm ν q g≤B1^u*Bp^(1-u)*E^(1/q:ℝ):=by
  intro B hB hρ1 d C hC K f κ ν E R L B1 Bp
  have hρ3:ρ≤1/3:=by have h:=hSmall;norm_num at h;linarith
  let x₀:=renewalLiteralRep (k:=k+1) ρ
  let F:=actualLiteralFullDensity (n:=n) (k:=k+1) hB ha hρ hρ1 hC η
  let μ:Measure (RenewalOldInput n×(Fin (k+1)→Bool)):=(renewalOldParameterLaw n).prod Measure.count
  have hF:Measurable F:=actualLiteralFullDensity_measurable hB ha hρ hρ1 hC η
  have hKAdapt(e:Fin (k+1)→Bool):renewalInputLawAdapted
      (fun l:Fin (n+1)=>renewalListScale B a l.val) (fun l=>renewalListScale_pos hB ha l.val) (K e):=
    (actualLiteralInput_adapted hB ha hρ hρ1 hC η e).2
  have hKInd:∀e,renewalNewestIndependent (fun v=>K e v):=actualLiteralStageLocation_ind hB ha hρ hρ1 hC η
  have hFPast(e:Fin (k+1)→Bool):renewalInputDensityAdapted
      (fun l:Fin (n+1)=>renewalListScale B a l.val) (fun l=>renewalListScale_pos hB ha l.val) (fun v=>F (v,e)):=
    (actualLiteralInput_adapted hB ha hρ hρ1 hC η e).1
  have hFInd:∀e,renewalNewestIndependent (fun v=>F (v,e)):=actualLiteralFullDensity_ind hB ha hρ hρ1 hC η
  have hOlder:∀(e:Fin (k+1)→Bool)(w:RenewalFamily (n+1))(t:ℝ)(l:Fin (n+1)),
      l.val < n → renewalActualOpenAt (t/renewalListScale B a l.val) (w l)→F ((w,t),e)=0:=
    actualLiteralInput_olderClosed hB ha hρ hρ1 hC η
  have hCarrier:renewalNormalizedCarrier d C=actualRescaledCantor ρ (k+1):=
    renewalNormalizedCarrier_cantor_eq hρ (by simpa using hd)
  have hComp:IsCompact C:=renewalPhysicalCantor_compact hρ.le hρ1
  have hCn:C.Nonempty:=renewalPhysicalCantor_nonempty ρ
  have hx₀:∀e,renewalScalarPoint (x₀ e)∈C:=fun e=>
    renewalLiteralGroup_subset ρ e (renewalLiteralRep_mem hρ hρ1 e)
  have hi:i.castSucc<Fin.last n:=Fin.castSucc_lt_last i
  let hm:i.val≤n:=Nat.le_of_lt i.isLt
  have hSupp:∀p:RenewalFamily i.val,∀v:ListInput (n-i.val) (k+1),
      ∀ᵐx∂renewalNormalizedLabelInput hm d K C x₀ p w₀ v,x∈actualSpatialGroup ρ v.2.2:=
    actualLiteralStage_normalized_support hm hB ha hρ hρ3 (by simpa using hd) η w₀
  obtain ⟨g,hg,hge,hN⟩:=renewalActualCorrection_qNorm hK₀ (by omega:0<k+1) ha hρ hSmall hSepρ K
    hKAdapt hKInd hComp hCn hCarrier x₀ hx₀ w₀ i.castSucc hi hSupp F hF hFPast hFInd hOlder hq hu hu1 hEq
  have hIn:actualPositiveEnergy μ q f≤E:=actualLiteralChild_energy_le_parent hB ha hρ hρ3 hD hd η w₀ hq.le hAC
  have hNorm:actualPositiveNorm ν q g≤B1^u*Bp^(1-u)*(actualPositiveEnergy μ q f)^(1/q:ℝ):=by
    change _≤B1^u*Bp^(1-u)*(actualPositiveEnergy μ q (renewalDescendedInput w₀ F))^(1/q:ℝ)
    rw [renewalDescendedInput_energy w₀ F hF hFInd q]
    exact hN
  refine ⟨g,hg,?_,hNorm.trans ?_⟩
  · change Measure.map Prod.fst ((renewalProjectedCorrection (B:=B) a ρ K C x₀ i.castSucc).withDensity
      (renewalDescendedInput w₀ F∘Prod.snd))=_
    unfold renewalProjectedCorrection
    rw [renewalAggregateCorrection_descended_weight a K C x₀ i.castSucc
      (renewalAnalyticPhysicalReport ρ d) F hF hFInd w₀]
    exact hge
  · exact mul_le_mul_right (ENNReal.rpow_le_rpow hIn (by positivity:0≤1/q)) _

end Caloric.Actual
