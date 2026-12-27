import Caloric.ActualRenewalCorrectionStrong
import Caloric.ActualRenewalProjectedCorrectionL1

/-! One actual original positive correction, full physical output
measure and same original input density. Its true old-record
joint satisfies both Lemma9 L1 and actual L7 3/2; interpolate on
that SAME positive joint, not on separately selected densities.
Source-only until primary actual L7 completes. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1500000

theorem renewalActualCorrection_qNorm {n K₀ k:ℕ}(hK₀:16≤K₀)(hk:0<k)
    {a:ℝ≥0}(ha:0<a){ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (K:CantorLabel k→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hK:∀j,renewalInputLawAdapted (fun l=>renewalListScale (2*K₀) a l.val)
          (fun l=>renewalListScale_pos (by omega) ha l.val) (K j))
    (hKInd:∀j,renewalNewestIndependent (fun v=>K j v))
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (hCarrier:renewalNormalizedCarrier (renewalYoungestLength (2*K₀) a n) C=actualRescaledCantor ρ k)
    (x₀:CantorLabel k→ℝ)(hx₀:∀j,renewalScalarPoint (x₀ j)∈C)(w₀:RenewalPhase)
    (i:Fin (n+1))(hi:i<Fin.last n)
    (hSupp:∀p:RenewalFamily i.val,∀v:ListInput (n-i.val) k,
      ∀ᵐx∂renewalNormalizedLabelInput (show i.val≤n from Nat.le_of_lt_succ i.isLt)
          (renewalYoungestLength (2*K₀) a n) K C x₀ p w₀ v,
        x∈actualSpatialGroup ρ v.2.2)
    (f:RenewalIncomingParam n×CantorLabel k→ℝ≥0∞)(hf:Measurable f)
    (hfPast:∀j,renewalInputDensityAdapted (fun l=>renewalListScale (2*K₀) a l.val)
          (fun l=>renewalListScale_pos (by omega) ha l.val) (fun v=>f (v,j)))
    (hfInd:∀j,renewalNewestIndependent (fun v=>f (v,j)))
    (hOlder:∀ (j:CantorLabel k) (w:RenewalFamily (n+1)) (t:ℝ) (l:Fin (n+1)),
      l.val<n → renewalActualOpenAt (t/renewalListScale (2*K₀) a l.val) (w l) → f ((w,t),j)=0)
    {q u:ℝ}(hq:1<q)(hu:0<u)(hu1:u<1)(hEq:1/q=u+(1-u)/(3/2)):
    let B:=2*K₀
    let L:=√(normalizedListScale B (n-i.val+1):ℝ)
    let B1:=ENNReal.ofReal ((3/(27*65537):ℝ)*(65537*√(((B:ℕ):ℝ)⁻¹))^(n-i.val))
    let Bp:=ENNReal.ofReal (2^100*L^4)
    let ν:Measure (RenewalFamily (n+1)×(ℝ×CantorLabel k)):=
      (renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod (Measure.count:Measure (CantorLabel k)))
    let μ:Measure (RenewalIncomingParam n×CantorLabel k):=
      (renewalParameterLaw n).prod (Measure.count:Measure (CantorLabel k))
    ∃g:RenewalFamily (n+1)×(ℝ×CantorLabel k)→ℝ≥0∞,Measurable g∧
      Measure.map Prod.fst ((renewalAggregateJointCorrection (B:=B) a K C x₀ i
        (renewalAnalyticPhysicalReport ρ (renewalYoungestLength B a n))).withDensity (f∘Prod.snd))=
          ν.withDensity g∧
      actualPositiveNorm ν q g≤B1^u*Bp^(1-u)*(actualPositiveEnergy μ q f)^(1/q:ℝ):=by
  intro B L B1 Bp ν μ
  let d:=renewalYoungestLength B a n
  let hm: i.val≤n:=Nat.le_of_lt_succ i.isLt
  let μ₀:Measure (RenewalOldInput n×CantorLabel k):=
    (renewalOldParameterLaw n).prod (Measure.count:Measure (CantorLabel k))
  let R:=renewalProjectedCorrection (B:=B) a ρ K C x₀ i
  let A:=renewalPhysicalL7Row (B:=B) (k:=k) hm a
  let f₀:=renewalDescendedInput w₀ f
  have hB:0<B:=by unfold B;omega
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  have hf₀:Measurable f₀:=renewalDescendedInput_measurable w₀ f hf
  have hR:R≤renewalProjectedAggregateLiveTail (B:=B) a ρ K C x₀ i.val:=
    renewalProjectedCorrection_le_live hB ha hρ hρ3 K hC.isClosed x₀ i
  letI:SigmaFinite ν:=by unfold ν;infer_instance
  have hA:Measurable A:=renewalPhysicalL7Row_measurable hm a
  have hAF:∀ᵐy∂ν,A y≠⊤:=ae_of_all _ (renewalPhysicalL7Row_finite hm a)
  have hRow:R.fst≤ν.withDensity A:=
    (Measure.map_mono hR measurable_fst).trans
      (renewalPhysicalProjectedL7_row hm hK₀ hk ha hρ hSmall hSepρ K hKInd hC.isClosed hCarrier x₀ w₀ hSupp)
  have hL1:(R.withDensity (fun z=>f₀ z.2^q)) univ≤B1*actualPositiveEnergy μ₀ q f₀:=
    renewalProjectedCorrection_actual_L1 hK₀ ha hρ hρ3 K hK hKInd hC hCn x₀ hx₀ w₀ i hi
      f hf hfPast hfInd hOlder (zero_lt_one.trans hq)
  let P:RenewalOldInput n×CantorLabel k→ℝ≥0∞:=fun v=>f₀ v^(q/(3/2:ℝ))
  have hP:Measurable P:=hf₀.pow_const _
  obtain ⟨v,hv,hvEq,hvE⟩:=renewalPhysicalProjectedL7_positive_subkernel hm hK₀ hk ha hρ hSmall hSepρ
    K hKInd hC.isClosed hCarrier x₀ w₀ hSupp R hR P hP
  have hPow:actualPositiveEnergy μ₀ (3/2) P=actualPositiveEnergy μ₀ q f₀:=by
    unfold actualPositiveEnergy P
    simp_rw [←ENNReal.rpow_mul,show q/(3/2:ℝ)*(3/2)=q by ring]
  rw [hPow] at hvE
  obtain ⟨g,hg,hgEq,hgN⟩:=actual_joint_transport_interpolation R ν μ₀ hA hAF hRow
    (p:=3/2) (by norm_num) hq hu hu1 hEq hf₀ hL1 ⟨v,hv,hvEq,hvE⟩
  refine ⟨g,hg,?_,?_⟩
  · change Measure.map Prod.fst ((renewalAggregateJointCorrection (B:=B) a K C x₀ i
      (renewalAnalyticPhysicalReport ρ d)).withDensity (f∘Prod.snd))=_
    rw [←renewalAggregateCorrection_descended_weight a K C x₀ i
      (renewalAnalyticPhysicalReport ρ d) f hf hfInd w₀]
    exact hgEq
  · change actualPositiveNorm ν q g≤_
    rw [←renewalDescendedInput_energy w₀ f hf hfInd q]
    exact hgN

end Caloric.Actual
