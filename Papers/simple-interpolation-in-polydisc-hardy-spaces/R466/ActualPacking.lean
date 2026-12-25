import R466.ActualLocalization
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace R466
open Set MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem signed_power_integrable {ι X:Type*} [Fintype ι] [MeasurableSpace X]
    (μ:Measure X) (v:ι→X→ℂ) {q:ℝ} (hq:0<q)
    (hv:∀ i,MemLp (v i) (ENNReal.ofReal q) μ) (ε:SignFamily ι) :
    Integrable (fun x=>‖signedSynthesis (fun i=>v i x) ε‖^q) μ := by
  have hq0:ENNReal.ofReal q≠0:=ENNReal.ofReal_ne_zero_iff.mpr hq
  have hmem:MemLp (fun x=>signedSynthesis (fun i=>v i x) ε) (ENNReal.ofReal q) μ:=by
    unfold signedSynthesis
    exact memLp_finset_sum _ (fun i _=>(hv i).const_mul (signValue ε i:ℂ))
  simpa only [ENNReal.toReal_ofReal hq.le] using hmem.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top

theorem signAverage_integral {ι X:Type*} [Fintype ι] [MeasurableSpace X]
    (μ:Measure X) (f:SignFamily ι→X→ℝ) (hf:∀ ε,Integrable (f ε) μ) :
    (∫ x,signAverage (fun ε=>f ε x) ∂μ)=signAverage (fun ε=>∫ x,f ε x ∂μ) := by
  simp only [signAverage,div_eq_mul_inv]
  rw [integral_mul_const,integral_finset_sum _ (fun ε _=>hf ε)]

theorem actual_amplitude_mass_lower {ι X:Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (μ:Measure X) (v:ι→X→ℂ) {q c A0:ℝ} (hq:1<q) (hq2:q<2)
    (hc:0<c) (hA0:0<A0)
    (hm:∀ i,Measurable (v i)) (hv:∀ i,MemLp (v i) (ENNReal.ofReal q) μ)
    (a:ι→ℝ) (ha:∀ i,0<a i)
    (hMass:∀ i,(∫ x,kernelAmplitude q v i x ∂μ)≤A0*a i)
    (hSign:c*(∑ i,a i)≤signAverage (fun ε=>∫ x,‖signedSynthesis (fun i=>v i x) ε‖^q ∂μ)) :
    let β:=1-q/2
    let η:=(c*A0^(-q/2))^(1/β)
    η*(∑ i,a i)≤∫ x,amplitudeMax q v x ∂μ := by
  let α:=q/2
  let β:=1-α
  let M:=amplitudeMax q v
  let W:=amplitudeSum q v
  let A:=∑ i,a i
  have hp:0<q:=by linarith
  have hα:0<α:=by dsimp [α];positivity
  have hβ:0<β:=by dsimp [β,α];linarith
  have hab:α+β=1:=by dsimp [β];ring
  have hA:0<A:=Finset.sum_pos (fun i _=>ha i) Finset.univ_nonempty
  have hu:∀ i,Integrable (kernelAmplitude q v i) μ:=by
    intro i
    simpa only [kernelAmplitude,ENNReal.toReal_ofReal hp.le] using (hv i).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  have hM:=integrable_amplitudeMax μ q v hm hu
  have hW:=integrable_amplitudeSum μ q v hu
  have hMn:∀ x,0≤M x:=amplitudeMax_nonneg q v
  have hWn:∀ x,0≤W x:=fun x=>Finset.sum_nonneg (fun _ _=>amplitude_nonneg _ _ _ _)
  obtain ⟨hInt,hHolder⟩:=actual_mixed_power_integral μ M W hM hW hMn hWn hα hβ hab
  have hIntSign:Integrable (fun x=>signAverage (fun ε=>‖signedSynthesis (fun i=>v i x) ε‖^q)) μ:=by
    unfold signAverage
    exact (integrable_finset_sum _ (fun ε _=>signed_power_integrable μ v hp hv ε)).div_const _
  have h1:c*A≤(∫ x,M x ∂μ)^β*(∫ x,W x ∂μ)^α:=by
    calc
      _≤signAverage (fun ε=>∫ x,‖signedSynthesis (fun i=>v i x) ε‖^q ∂μ):=hSign
      _=∫ x,signAverage (fun ε=>‖signedSynthesis (fun i=>v i x) ε‖^q) ∂μ:=
        (signAverage_integral μ _ (fun ε=>signed_power_integrable μ v hp hv ε)).symm
      _≤∫ x,M x^β*W x^α ∂μ:=integral_mono hIntSign hInt (fun x=>actual_pointwise_localization v hp hq2 x)
      _≤_:=hHolder
  have hWmass:(∫ x,W x ∂μ)≤A0*A:=by
    unfold W amplitudeSum A
    rw [integral_finset_sum _ (fun i _=>hu i),Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>hMass i)
  let I:=∫ x,M x ∂μ
  have hI:0≤I:=integral_nonneg hMn
  have h2:c*A≤I^β*(A0*A)^α:=h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg hWn) hWmass hα.le) (Real.rpow_nonneg hI _))
  let η:ℝ:=(c*A0^(-α))^(1/β)
  have hη:0<η:=Real.rpow_pos_of_pos (mul_pos hc (Real.rpow_pos_of_pos hA0 _)) _
  have hηpow:η^β=c*A0^(-α) := by
    unfold η
    rw [←Real.rpow_mul (by positivity),one_div_mul_cancel (ne_of_gt hβ),Real.rpow_one]
  have hAfac: A^α*A^β=A:=by rw [←Real.rpow_add hA,hab,Real.rpow_one]
  have hA0fac:A0^(-α)*A0^α=1:=by rw [←Real.rpow_add hA0,neg_add_cancel,Real.rpow_zero]
  have hfac:0<(A0*A)^α:=Real.rpow_pos_of_pos (mul_pos hA0 hA) _
  have hcalc : (η*A)^β*(A0*A)^α=c*A := by
    rw [Real.mul_rpow hη.le hA.le,Real.mul_rpow hA0.le hA.le,hηpow]
    calc _=c*(A0^(-α)*A0^α)*(A^α*A^β):=by ring
      _=_:=by rw [hA0fac,hAfac,mul_one]
  have hpow:(η*A)^β≤I^β := (le_of_mul_le_mul_right (hcalc.le.trans h2) hfac)
  change (c*A0^(-q/2))^(1/(1-q/2))*A≤I
  rw [show -q/2=-(q/2) by ring]
  exact (Real.rpow_le_rpow_iff (mul_nonneg hη.le hA.le) hI hβ).mp hpow

theorem actual_amplitude_tail_bound {ι X:Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (μ:Measure X) (v:ι→X→ℂ) (q:ℝ)
    (hm:∀ i,Measurable (v i)) (hv:∀ i,Integrable (kernelAmplitude q v i) μ)
    (R:ι→Set X) (hR:∀ i,MeasurableSet (R i))
    (M0 δ:ℝ) (hM0:0≤M0) (a:ι→ℝ)
    (hCap:∀ i x,kernelAmplitude q v i x≤M0)
    (hTail:∀ i,(∫ x in (R i)ᶜ,kernelAmplitude q v i x ∂μ)≤δ*a i)
    (hFin:μ (⋃ i,R i)≠∞) :
    ∫ x,amplitudeMax q v x ∂μ≤M0*μ.real (⋃ i,R i)+δ*(∑ i,a i) := by
  classical
  let S:=⋃ i,R i
  let g:X→ℝ:=fun x=>S.indicator (fun _=>M0) x
  let w:ι→X→ℝ:=fun i=>(R i)ᶜ.indicator (kernelAmplitude q v i)
  have hS:MeasurableSet S:=MeasurableSet.iUnion hR
  haveI : IsFiniteMeasure (μ.restrict S):=⟨by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter];exact lt_top_iff_ne_top.mpr hFin⟩
  have hg:Integrable g μ:=(integrable_indicator_iff hS).mpr (integrable_const M0)
  have hw:∀ i,Integrable (w i) μ:=fun i=>(hv i).indicator (hR i).compl
  have hI:Integrable (fun x=>g x+∑ i,w i x) μ:=hg.add (integrable_finset_sum _ (fun i _=>hw i))
  have hpoint:∀ x,amplitudeMax q v x≤g x+∑ i,w i x:=by
    intro x
    by_cases hx:x∈S
    · have hgg:g x=M0:=indicator_of_mem hx _
      rw [hgg]
      have hsum:0≤∑ i,w i x:=Finset.sum_nonneg (fun i _=>indicator_nonneg (fun _ _=>amplitude_nonneg _ _ _ _) _)
      have hmax:amplitudeMax q v x≤M0:=Finset.sup'_le _ _ (fun i _=>hCap i x)
      linarith
    · have hgg:g x=0:=indicator_of_notMem hx _
      rw [hgg,zero_add]
      have he:∀ i,w i x=kernelAmplitude q v i x:=by
        intro i
        apply indicator_of_mem
        exact fun hi=>hx (mem_iUnion.mpr ⟨i,hi⟩)
      simp only [he]
      exact amplitudeMax_le_sum q v x
  calc
    _≤∫ x,g x+∑ i,w i x ∂μ:=integral_mono (integrable_amplitudeMax μ q v hm hv) hI hpoint
    _=M0*μ.real S+∑ i,∫ x in (R i)ᶜ,kernelAmplitude q v i x ∂μ:=by
      rw [integral_add hg (integrable_finset_sum _ (fun i _=>hw i)),integral_finset_sum _ (fun i _=>hw i)]
      rw [show ∫ x,g x ∂μ=M0*μ.real S by rw [integral_indicator_const _ hS];simp [smul_eq_mul,mul_comm]]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact integral_indicator (hR i).compl
    _≤_:=by rw [Finset.mul_sum];exact add_le_add_left (Finset.sum_le_sum (fun i _=>hTail i)) _

/-- Version 3 Lemma 3.1: arbitrary actual measure space, precise
constant M0/(η−δ), real masses represented in ENNReal if the union has
infinite measure. Measurable and integrable hypotheses express the
original finite integrals, not an assumed packing bound. -/
theorem actual_random_sign_localization {ι X:Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (μ:Measure X) (v:ι→X→ℂ) {q c A0 M0 δ:ℝ}
    (hq:1<q) (hq2:q<2) (hc:0<c) (hA0:0<A0) (hM0:0<M0)
    (hm:∀ i,Measurable (v i)) (hv:∀ i,MemLp (v i) (ENNReal.ofReal q) μ)
    (a:ι→ℝ) (ha:∀ i,0<a i)
    (R:ι→Set X) (hR:∀ i,MeasurableSet (R i))
    (hMass:∀ i,(∫ x,kernelAmplitude q v i x ∂μ)≤A0*a i)
    (hCap:∀ i x,kernelAmplitude q v i x≤M0)
    (hTail:∀ i,(∫ x in (R i)ᶜ,kernelAmplitude q v i x ∂μ)≤δ*a i)
    (hSign:c*(∑ i,a i)≤signAverage (fun ε=>∫ x,‖signedSynthesis (fun i=>v i x) ε‖^q ∂μ))
    (hδ:δ<(c*A0^(-q/2))^(1/(1-q/2))) :
    ENNReal.ofReal (∑ i,a i)≤ENNReal.ofReal (M0/((c*A0^(-q/2))^(1/(1-q/2))-δ))*μ (⋃ i,R i) := by
  let η:ℝ:=(c*A0^(-q/2))^(1/(1-q/2))
  have hηδ:0<η-δ:=sub_pos.mpr hδ
  have hconst:0<M0/(η-δ):=div_pos hM0 hηδ
  by_cases hFin:μ (⋃ i,R i)=∞
  · rw [hFin,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hconst)]
    exact le_top
  · have hu:∀ i,Integrable (kernelAmplitude q v i) μ:=by
      intro i
      have hp:0<q:=by linarith
      simpa only [kernelAmplitude,ENNReal.toReal_ofReal hp.le] using (hv i).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    have hl:=actual_amplitude_mass_lower μ v hq hq2 hc hA0 hm hv a ha hMass hSign
    have ht:=actual_amplitude_tail_bound μ v q hm hu R hR M0 δ hM0.le a hCap hTail hFin
    have hA:0≤∑ i,a i:=Finset.sum_nonneg (fun i _=>(ha i).le)
    have hh:(∑ i,a i)≤M0/(η-δ)*μ.real (⋃ i,R i):=by
      rw [div_mul_eq_mul_div,le_div_iff₀ hηδ]
      have h:=hl.trans ht
      change η*(∑ i,a i)≤_ at h
      nlinarith
    exact (ENNReal.ofReal_le_ofReal hh).trans_eq (by rw [ENNReal.ofReal_mul hconst.le,Measure.real,ENNReal.ofReal_toReal hFin])

end
end R466
