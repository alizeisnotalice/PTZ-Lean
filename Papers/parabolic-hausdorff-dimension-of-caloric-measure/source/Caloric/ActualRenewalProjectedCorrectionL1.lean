import Caloric.ActualRenewalOldInputJoint
import Caloric.ActualRenewalAnalyticReport

/-! The exact actual Lemma9 adapted L1 estimate descends to the
same old-record correction joint used by the actual physical L7
3/2 estimate. Positive input powers remain adapted and newest-
independent. Source-only until primary Cantor label dependency. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1100000

theorem renewalProjectedCorrection_actual_L1 {n K₀ k:ℕ}(hK₀:16≤K₀){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:(Fin k→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hK:∀j,renewalInputLawAdapted (fun l=>renewalListScale (2*K₀) a l.val)
          (fun l=>renewalListScale_pos (by omega) ha l.val) (K j))
    (hKInd:∀j,renewalNewestIndependent (fun v=>K j v))
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (x₀:(Fin k→Bool)→ℝ)(hx₀:∀j,renewalScalarPoint (x₀ j)∈C)(w₀:RenewalPhase)
    (i:Fin (n+1))(hi:i<Fin.last n)
    (f:RenewalIncomingParam n×(Fin k→Bool)→ℝ≥0∞)(hf:Measurable f)
    (hfPast:∀j,renewalInputDensityAdapted (fun l=>renewalListScale (2*K₀) a l.val)
          (fun l=>renewalListScale_pos (by omega) ha l.val) (fun v=>f (v,j)))
    (hfInd:∀j,renewalNewestIndependent (fun v=>f (v,j)))
    (hOlder:∀ (j:(Fin k→Bool)) (w:RenewalFamily (n+1)) (t:ℝ) (l:Fin (n+1)),
      l.val<n → renewalActualOpenAt (t/renewalListScale (2*K₀) a l.val) (w l) → f ((w,t),j)=0)
    {q:ℝ}(hq:0<q):
    let d:=renewalYoungestLength (2*K₀) a n
    let L:=renewalAnalyticPhysicalReport (n:=n) (k:=k) ρ d
    let R:=renewalAggregateJointCorrection (B:=2*K₀) a K C x₀ i L
    let R':=actualJointInputMap R (renewalOldInputRecord (I:=(Fin k→Bool)))
    let f₀:=renewalDescendedInput w₀ f
    ((R'.withDensity (fun z=>f₀ z.2^q)) univ)≤
      ENNReal.ofReal ((3/(27*65537):ℝ)*(65537*√(((2*K₀:ℕ):ℝ)⁻¹))^(n-i.val))*
        actualPositiveEnergy ((renewalOldParameterLaw n).prod (Measure.count:Measure ((Fin k→Bool)))) q f₀:=by
  intro d L R R' f₀
  let r:Fin (n+1)→ℝ:=fun l=>renewalListScale (2*K₀) a l.val
  have hr:∀l,0<r l:=fun l=>renewalListScale_pos (by omega) ha l.val
  let F:RenewalIncomingParam n×(Fin k→Bool)→ℝ≥0∞:=fun v=>f v^q
  have hF:Measurable F:=hf.pow_const q
  have hZero:(0:ℝ≥0∞)^q=0:=ENNReal.zero_rpow_of_pos hq
  have hPast(j:(Fin k→Bool)):renewalInputDensityAdapted r hr (fun v=>F (v,j)):=by
    intro t
    exact (hfPast j t).pow_const _
  have hInd(j:(Fin k→Bool)):renewalNewestIndependent (fun v=>F (v,j)):=by
    intro w w' t h
    exact congrArg (fun x:ℝ≥0∞=>x^q) (hfInd j w w' t h)
  have hOld(j:(Fin k→Bool))(w:RenewalFamily (n+1))(t:ℝ)(l:Fin (n+1))
      (hl:l.val<n)(ho:renewalActualOpenAt (t/r l) (w l)):
      F ((w,t),j)=0:=by unfold F;rw [hOlder j w t l hl ho,hZero]
  have hL:Measurable L:=renewalAnalyticPhysicalReport_measurable hρ hρ3 d
  have hMain:=renewalAggregateJointCorrection_L1 hK₀ ha K hK hKInd hC hCn x₀ hx₀ w₀ i hi
    L hL F hF hPast hInd hOld
  have hF₀:Measurable f₀:=renewalDescendedInput_measurable w₀ f hf
  have hDesc:∀v,(f₀ (renewalOldInputRecord v))^q=F v:=fun v=>
    congrArg (fun x:ℝ≥0∞=>x^q) (renewalDescendedInput_eq w₀ f hfInd v)
  have hMass:=actualJointInputMap_weighted_mass R renewalOldInputRecord renewalOldInputRecord_measurable
    (fun v=>f₀ v^q) (hF₀.pow_const q)
  have hEq:(fun z:(RenewalFamily (n+1)×(ℝ×(Fin k→Bool)))×(RenewalIncomingParam n×(Fin k→Bool))=>
      (f₀ (renewalOldInputRecord z.2))^q)=F∘Prod.snd:=by
    funext z
    exact hDesc z.2
  change (R'.withDensity (fun z=>f₀ z.2^q)) univ≤_
  change (R'.withDensity (fun z=>f₀ z.2^q)) univ=
    (R.withDensity (fun z=>(f₀ (renewalOldInputRecord z.2))^q)) univ at hMass
  rw [hEq] at hMass
  rw [hMass,renewalDescendedInput_energy w₀ f hf hfInd q]
  exact hMain

end Caloric.Actual
