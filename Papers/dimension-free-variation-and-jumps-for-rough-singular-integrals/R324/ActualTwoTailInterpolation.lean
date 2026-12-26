import R324.ActualTwoTailPowerIntegrals
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}[SigmaFinite μ]
/-- Literal two-sided truncated tail interpolation. Both terms are
computed by Tonelli, including the zero-input branch at infinity.
The endpoint constants need not be uniform in auxiliary parameters. -/
theorem actual_strong_from_two_truncated_tails {F G:X→ℝ}(hmF:Measurable F)(hmG:Measurable G)
    (hF:∀x,0≤F x)(hG:∀x,0≤G x){r p s a:ℝ}(hr:0<r)(hrp:r<p)(hps:p<s)(hp:1<p)(ha:0<a)
    (Cr Cs:ℝ≥0∞)
    (hTail:∀t,0<t→μ {x|t<G x}≤Cr*ENNReal.ofReal (t^(-r))*(∫⁻x in {x|a*t<F x},ENNReal.ofReal ((F x)^r) ∂μ)+
      Cs*ENNReal.ofReal (t^(-s))*(∫⁻x in {x|F x≤a*t},ENNReal.ofReal ((F x)^s) ∂μ)):
    (∫⁻x,ENNReal.ofReal ((G x)^p) ∂μ)≤
      (Cr*ENNReal.ofReal p*ENNReal.ofReal (a^(r-p)/(p-r))+
        Cs*ENNReal.ofReal p*ENNReal.ofReal (a^(s-p)/(s-p)))*(∫⁻x,ENNReal.ofReal ((F x)^p) ∂μ):=by
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  let A:ℝ×X→ℝ≥0∞:=fun z=>({z:ℝ×X|a*z.1<F z.2}).indicator
    (fun z=>ENNReal.ofReal ((F z.2)^r)*ENNReal.ofReal (z.1^(p-r-1))) z
  let B:ℝ×X→ℝ≥0∞:=fun z=>({z:ℝ×X|F z.2≤a*z.1}).indicator
    (fun z=>ENNReal.ofReal ((F z.2)^s)*ENNReal.ofReal (z.1^(p-s-1))) z
  have hmA:Measurable A:=(((hmF.comp measurable_snd).pow_const r).ennreal_ofReal.mul
    ((measurable_fst.pow_const (p-r-1)).ennreal_ofReal)).indicator
    (measurableSet_lt (measurable_const.mul measurable_fst) (hmF.comp measurable_snd))
  have hmB:Measurable B:=(((hmF.comp measurable_snd).pow_const s).ennreal_ofReal.mul
    ((measurable_fst.pow_const (p-s-1)).ennreal_ofReal)).indicator
    (measurableSet_le (hmF.comp measurable_snd) (measurable_const.mul measurable_fst))
  have hAi:∀t,(∫⁻x,A (t,x) ∂μ)=(∫⁻x in {x|a*t<F x},ENNReal.ofReal ((F x)^r) ∂μ)*ENNReal.ofReal (t^(p-r-1)):=by
    intro t
    have he:∀x,A (t,x)=({x:X|a*t<F x}).indicator
      (fun x=>ENNReal.ofReal ((F x)^r)*ENNReal.ofReal (t^(p-r-1))) x:=by
      intro x;unfold A;by_cases hx:a*t<F x <;> simp [hx]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_lt measurable_const hmF),lintegral_mul_const _ (hmF.pow_const r).ennreal_ofReal]
  have hBi:∀t,(∫⁻x,B (t,x) ∂μ)=(∫⁻x in {x|F x≤a*t},ENNReal.ofReal ((F x)^s) ∂μ)*ENNReal.ofReal (t^(p-s-1)):=by
    intro t
    have he:∀x,B (t,x)=({x:X|F x≤a*t}).indicator
      (fun x=>ENNReal.ofReal ((F x)^s)*ENNReal.ofReal (t^(p-s-1))) x:=by
      intro x;unfold B;by_cases hx:F x≤a*t <;> simp [hx]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_le hmF measurable_const),lintegral_mul_const _ (hmF.pow_const s).ennreal_ofReal]
  rw [R17.power_layercake hmG hG hp]
  change (∫⁻t,μ {x|t<G x}*ENNReal.ofReal (p*t^(p-1)) ∂ν)≤_
  have hP:∀ᵐt∂ν,μ {x|t<G x}*ENNReal.ofReal (p*t^(p-1))≤
      Cr*ENNReal.ofReal p*(∫⁻x,A (t,x) ∂μ)+Cs*ENNReal.ofReal p*(∫⁻x,B (t,x) ∂μ):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0:0<t:=ht
    refine (mul_le_mul_right' (hTail t ht0) _).trans_eq ?_
    have he:∀e:ℝ,ENNReal.ofReal (t^(-e))*ENNReal.ofReal (p*t^(p-1))=
        ENNReal.ofReal p*ENNReal.ofReal (t^(p-e-1)):=by
      intro e
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),←ENNReal.ofReal_mul (by linarith:0≤p)]
      congr 1
      rw [show t^(-e)*(p*t^(p-1))=p*(t^(-e)*t^(p-1)) by ring,←Real.rpow_add ht0]
      congr 2;ring
    rw [hAi,hBi,add_mul]
    have h1:=he r
    have h2:=he s
    calc
      _=Cr*(ENNReal.ofReal (t^(-r))*ENNReal.ofReal (p*t^(p-1)))*(∫⁻x in {x|a*t<F x},ENNReal.ofReal ((F x)^r) ∂μ)+
        Cs*(ENNReal.ofReal (t^(-s))*ENNReal.ofReal (p*t^(p-1)))*(∫⁻x in {x|F x≤a*t},ENNReal.ofReal ((F x)^s) ∂μ):=by ring
      _=_:=by rw [h1,h2];ring
  refine (lintegral_mono_ae hP).trans_eq ?_
  rw [lintegral_add_left (measurable_const.mul hmA.lintegral_prod_right'),
    lintegral_const_mul _ hmA.lintegral_prod_right',lintegral_const_mul _ hmB.lintegral_prod_right']
  have hSwapA:(∫⁻t,∫⁻x,A (t,x) ∂μ ∂ν)=∫⁻x,∫⁻t,A (t,x) ∂ν ∂μ:=lintegral_lintegral_swap hmA.aemeasurable
  have hSwapB:(∫⁻t,∫⁻x,B (t,x) ∂μ ∂ν)=∫⁻x,∫⁻t,B (t,x) ∂ν ∂μ:=lintegral_lintegral_swap hmB.aemeasurable
  rw [hSwapA,hSwapB]
  have hA:∀x,(∫⁻t,A (t,x) ∂ν)=ENNReal.ofReal (a^(r-p)/(p-r))*ENNReal.ofReal ((F x)^p):=by
    intro x
    have he:∀t,A (t,x)=({t:ℝ|a*t<F x}).indicator
      (fun t=>ENNReal.ofReal ((F x)^r)*ENNReal.ofReal (t^(p-r-1))) t:=by
      intro t;unfold A;by_cases hx:a*t<F x <;> simp [hx]
    simp_rw [he]
    exact high_tail_point_power (hF x) ha hr hrp
  have hB:∀x,(∫⁻t,B (t,x) ∂ν)=ENNReal.ofReal (a^(s-p)/(s-p))*ENNReal.ofReal ((F x)^p):=by
    intro x
    have he:∀t,B (t,x)=({t:ℝ|F x≤a*t}).indicator
      (fun t=>ENNReal.ofReal ((F x)^s)*ENNReal.ofReal (t^(p-s-1))) t:=by
      intro t;unfold B;by_cases hx:F x≤a*t <;> simp [hx]
    simp_rw [he]
    exact low_tail_point_power (hF x) ha (by linarith) hps
  simp_rw [hA,hB,lintegral_const_mul _ (hmF.pow_const p).ennreal_ofReal]
  ring
end
end R324
