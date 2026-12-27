import Caloric.ActualRenewalPhysicalL7Bounds

/-! The true projected positive correction is dominated by its
actual retained live-tail transport; the verified normalized row
and column bound thus apply to every genuine physical correction.
The arbitrary old-input weight is permitted, before requiring
adaptedness for L1. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1300000

def renewalProjectedCorrection {n B k:ℕ}(a:ℝ≥0)(ρ:ℝ)
    (K:CantorLabel k→Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:CantorLabel k→ℝ)(i:Fin (n+1)):=
  actualJointInputMap
    (renewalAggregateJointCorrection (B:=B) a K C x₀ i
      (renewalAnalyticPhysicalReport (k:=k) ρ (renewalYoungestLength B a n)))
    renewalOldInputRecord

theorem renewalProjectedCorrection_le_live {n B k:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:CantorLabel k→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:CantorLabel k→ℝ)(i:Fin (n+1)):
    renewalProjectedCorrection (B:=B) a ρ K C x₀ i≤
      renewalProjectedAggregateLiveTail (B:=B) a ρ K C x₀ i.val:=by
  unfold renewalProjectedCorrection renewalProjectedAggregateLiveTail
  exact actualJointInputMap_mono
    (renewalAggregateJointCorrection_le hB ha K hC x₀ i _
      (renewalAnalyticPhysicalReport_measurable hρ hρ3 _)) _ renewalOldInputRecord_measurable

/-- A physical positive subkernel of the true projected live tail
has the original literal L7 3/2 strong estimate, including an
explicit output density and no assumption of output time AC. -/
theorem renewalPhysicalProjectedL7_positive_subkernel {n m K₀ k:ℕ}(hm:m≤n)(hK₀:16≤K₀)(hk:0<k)
    {a:ℝ≥0}(ha:0<a){ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (K:CantorLabel k→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hK:∀i,renewalNewestIndependent (fun v=>K i v))
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (hCarrier:renewalNormalizedCarrier (renewalYoungestLength (2*K₀) a n) C=actualRescaledCantor ρ k)
    (x₀:CantorLabel k→ℝ)(w₀:RenewalPhase)
    (hSupp:∀p:RenewalFamily m,∀v:ListInput (n-m) k,
      ∀ᵐx∂renewalNormalizedLabelInput hm (renewalYoungestLength (2*K₀) a n) K C x₀ p w₀ v,
        x∈actualSpatialGroup ρ v.2.2)
    (R:Measure ((RenewalFamily (n+1)×(ℝ×CantorLabel k))×(RenewalOldInput n×CantorLabel k)))
    (hR:R≤renewalProjectedAggregateLiveTail (B:=2*K₀) a ρ K C x₀ m)
    (f:RenewalOldInput n×CantorLabel k→ℝ≥0∞)(hf:Measurable f):
    let L:=√(normalizedListScale (2*K₀) (n-m+1):ℝ)
    let ν:Measure (RenewalFamily (n+1)×(ℝ×CantorLabel k)):=
      (renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod (Measure.count:Measure (CantorLabel k)))
    let μ:Measure (RenewalOldInput n×CantorLabel k):=
      (renewalOldParameterLaw n).prod (Measure.count:Measure (CantorLabel k))
    ∃g:RenewalFamily (n+1)×(ℝ×CantorLabel k)→ℝ≥0∞,Measurable g∧
      Measure.map Prod.fst (R.withDensity (f∘Prod.snd))=ν.withDensity g∧
      actualPositiveEnergy ν (3/2) g≤(ENNReal.ofReal (2^100*L^4))^(3/2:ℝ)*
        actualPositiveEnergy μ (3/2) f:=by
  intro L ν μ
  let A:=renewalPhysicalL7Row (B:=2*K₀) (k:=k) hm a
  have hA:Measurable A:=renewalPhysicalL7Row_measurable hm a
  have hAF:∀ᵐy∂ν,A y≠⊤:=ae_of_all _ (renewalPhysicalL7Row_finite hm a)
  letI:SigmaFinite ν:=by unfold ν;infer_instance
  have hRow:R.fst≤ν.withDensity A:=
    (Measure.map_mono hR measurable_fst).trans (renewalPhysicalProjectedL7_row hm hK₀ hk ha
      hρ hSmall hSepρ K hK hC hCarrier x₀ w₀ hSupp)
  have hCol(h:RenewalOldInput n×CantorLabel k→ℝ≥0∞)(hh:Measurable h):
      (∫⁻z,A z.1^(3/2-1:ℝ)*h z.2∂R)≤ENNReal.ofReal (2^90*L^3)*∫⁻x,h x∂μ:=by
    rw [show (3/2-1:ℝ)=1/2 by norm_num]
    exact (lintegral_mono' hR le_rfl).trans (renewalPhysicalProjectedL7_column hm hK₀ hk ha
      hρ hSmall hSepρ K hK hC hCarrier x₀ w₀ hSupp h hh)
  obtain ⟨g,hg,he,hp⟩:=actual_positive_transport_energy R ν μ hA hAF hRow
    (p:=3/2) (by norm_num) (ENNReal.ofReal (2^90*L^3)) hCol hf
  have hL:1≤L:=by
    unfold L
    simpa using sqrt_le_sqrt (show (1:ℝ)≤(normalizedListScale (2*K₀) (n-m+1):ℝ)
      from normalizedListScale_ge_one (by omega))
  have hc:=ENNReal.rpow_le_rpow (literal_list_norm_coefficient hL) (by norm_num :0≤(3/2:ℝ))
  rw [←ENNReal.rpow_mul,show (2/3:ℝ)*(3/2)=1 by norm_num,ENNReal.rpow_one] at hc
  refine ⟨g,hg,he,hp.trans ?_⟩
  exact mul_le_mul_left hc _

end Caloric.Actual
