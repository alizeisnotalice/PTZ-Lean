import R324.ActualPositiveAnnulusTransport
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
lemma actual_positiveAnnulus_pair_ennreal {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F){h:Plane→ℝ≥0∞}(hm:Measurable h):
    (∫⁻x,positiveAnnulus K R F x*h x)=
      ∫⁻x,F x*(∫⁻p,h (x+annulusShift R p) ∂annularAbsMeasure K):=by
  let ν:=annularAbsMeasure K
  letI:IsFiniteMeasure ν:=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite ν:=IsFiniteMeasure.toSigmaFinite _
  let A:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F (p.1-annulusShift R p.2)*h p.1
  let B:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F p.1*h (p.1+annulusShift R p.2)
  have hmA:Measurable A:=(hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd))).mul
    (hm.comp measurable_fst)
  have hmB:Measurable B:=(hF.comp measurable_fst).mul
    (hm.comp (measurable_fst.add ((annulusShift_measurable R).comp measurable_snd)))
  calc
    _=∫⁻p,A p ∂volume.prod ν:=by
      rw [lintegral_prod _ hmA.aemeasurable]
      apply lintegral_congr
      intro x
      unfold positiveAnnulus A
      have hMe:Measurable (fun p=>F (x-annulusShift R p)):=hF.comp (measurable_const.sub (annulusShift_measurable R))
      change (∫⁻p,F (x-annulusShift R p) ∂ν)*h x=∫⁻p,F (x-annulusShift R p)*h x ∂ν
      exact (lintegral_mul_const _ hMe).symm
    _=∫⁻p,B p ∂volume.prod ν:=by
      rw [lintegral_prod_symm _ hmA.aemeasurable,lintegral_prod_symm _ hmB.aemeasurable]
      apply lintegral_congr
      intro p
      have hM:=measurePreserving_add_right (volume:Measure Plane) (annulusShift R p)
      have hMe:Measurable (fun x:Plane=>A (x,p)):=hmA.comp (measurable_id.prodMk measurable_const)
      have hEq:=hM.lintegral_comp hMe
      simp only [A,B,add_sub_cancel_right] at hEq
      exact hEq.symm
    _=_:=by
      rw [lintegral_prod _ hmB.aemeasurable]
      apply lintegral_congr
      intro x
      unfold B
      have hMe:Measurable (fun p=>h (x+annulusShift R p)):=hm.comp (measurable_const.add (annulusShift_measurable R))
      change (∫⁻p,F x*h (x+annulusShift R p) ∂ν)=F x*(∫⁻p,h (x+annulusShift R p) ∂ν)
      exact lintegral_const_mul _ hMe


lemma positiveAnnulus_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}{B:ℝ≥0∞}(hB:∀x,F x≤B)(x:Plane):
    positiveAnnulus K R F x≤angularMass K*B:=by
  unfold positiveAnnulus
  refine (lintegral_mono (fun p=>hB _)).trans_eq ?_
  rw [lintegral_const,annularAbsMeasure_mass hmK hK,mul_comm]
lemma positiveAnnulus_square_majorize {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hmF:Measurable F)(x:Plane):
    (positiveAnnulus K R F x)^2≤angularMass K*positiveAnnulus K R (fun y=>F y^2) x:=by
  unfold positiveAnnulus
  have hm:Measurable (fun p:Circle×ℝ=>F (x-annulusShift R p)):=hmF.comp (measurable_const.sub (annulusShift_measurable R))
  have h:=lintegral_power_le_mass (annularAbsMeasure K) _ hm (p:=2) (by norm_num)
  rw [annularAbsMeasure_mass hmK hK,show (2:ℝ)-1=1 by norm_num,ENNReal.rpow_one] at h
  simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h
end
end R324
