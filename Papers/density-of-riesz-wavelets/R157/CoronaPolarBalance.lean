import R157.CoronaPolarAngular
namespace R157
open Real
open Set Filter Function Complex MeasureTheory Metric
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 500000

abbrev coronaThetaInterval:=uIcc (0:ℝ) (2*Real.pi)
def coronaThetaMean (g:ℝ→ℂ):ℂ:=coronaAngularMean (fun _=>g) 0

lemma coronaThetaMean_add {g h:ℝ→ℂ}
    (hg:IntervalIntegrable g volume 0 (2*Real.pi))(hh:IntervalIntegrable h volume 0 (2*Real.pi)):
    coronaThetaMean (fun t=>g t+h t)=coronaThetaMean g+coronaThetaMean h:=by
  unfold coronaThetaMean coronaAngularMean
  rw [intervalIntegral.integral_add hg hh,smul_add]
lemma coronaThetaMean_sub {g h:ℝ→ℂ}
    (hg:IntervalIntegrable g volume 0 (2*Real.pi))(hh:IntervalIntegrable h volume 0 (2*Real.pi)):
    coronaThetaMean (fun t=>g t-h t)=coronaThetaMean g-coronaThetaMean h:=by
  unfold coronaThetaMean coronaAngularMean
  rw [intervalIntegral.integral_sub hg hh,smul_sub]
lemma coronaThetaMean_mul (c:ℂ)(g:ℝ→ℂ):
    coronaThetaMean (fun t=>c*g t)=c*coronaThetaMean g:=by
  unfold coronaThetaMean coronaAngularMean
  rw [intervalIntegral.integral_const_mul]
  simp only [Complex.real_smul]
  ring
lemma coronaThetaMean_congr {g h:ℝ→ℂ}(he:∀t∈coronaThetaInterval,g t=h t):
    coronaThetaMean g=coronaThetaMean h:=by
  unfold coronaThetaMean coronaAngularMean
  rw [intervalIntegral.integral_congr he]

lemma coronaUnitCircle_contDiff:ContDiff ℝ ⊤ coronaUnitCircle:=by
  unfold coronaUnitCircle
  exact (Complex.contDiff_exp (𝕜:=ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
lemma coronaUnitCircle_mul_conj (θ:ℝ):
    coronaUnitCircle θ*conj (coronaUnitCircle θ)=1:=by
  rw [Complex.mul_conj',coronaUnitCircle_norm];norm_num

lemma coronaPolarZ_cont_at_radius {R:ℝ}{F:ℂ→ℂ}
    (hF:ContDiffOn ℝ 1 F (ball 0 R)){r:ℝ}(hr:r∈Ioo (-R) R):
    ContinuousOn (coronaPolarZ F r) coronaThetaInterval:=by
  let j:ℝ→ℝ×ℝ:=fun θ=>(r,θ)
  have hj:Continuous j:=continuous_const.prodMk continuous_id
  have hMap:MapsTo j coronaThetaInterval (Ioo (-R) R ×ˢ coronaThetaInterval):=
    fun θ hθ=>⟨hr,hθ⟩
  have hT:ContinuousOn (coronaPolarZ F).uncurry (Ioo (-R) R ×ˢ coronaThetaInterval):=coronaPolarZ_continuousOn hF
  change ContinuousOn ((coronaPolarZ F).uncurry ∘ j) coronaThetaInterval
  exact hT.comp hj.continuousOn hMap
lemma coronaPolarBar_cont_at_radius {R:ℝ}{F:ℂ→ℂ}
    (hF:ContDiffOn ℝ 1 F (ball 0 R)){r:ℝ}(hr:r∈Ioo (-R) R):
    ContinuousOn (coronaPolarBar F r) coronaThetaInterval:=by
  let j:ℝ→ℝ×ℝ:=fun θ=>(r,θ)
  have hj:Continuous j:=continuous_const.prodMk continuous_id
  have hMap:MapsTo j coronaThetaInterval (Ioo (-R) R ×ˢ coronaThetaInterval):=
    fun θ hθ=>⟨hr,hθ⟩
  have hT:ContinuousOn (coronaPolarBar F).uncurry (Ioo (-R) R ×ˢ coronaThetaInterval):=coronaPolarBar_continuousOn hF
  change ContinuousOn ((coronaPolarBar F).uncurry ∘ j) coronaThetaInterval
  exact hT.comp hj.continuousOn hMap
lemma coronaPolarF_cont_at_radius {R:ℝ}{F:ℂ→ℂ}
    (hF:ContDiffOn ℝ 1 F (ball 0 R)){r:ℝ}(hr:r∈Ioo (-R) R):
    ContinuousOn (coronaPolarF F r) coronaThetaInterval:=by
  let j:ℝ→ℝ×ℝ:=fun θ=>(r,θ)
  have hj:Continuous j:=continuous_const.prodMk continuous_id
  have hMap:MapsTo j coronaThetaInterval (Ioo (-R) R ×ˢ coronaThetaInterval):=
    fun θ hθ=>⟨hr,hθ⟩
  have hT:ContinuousOn (coronaPolarF F).uncurry (Ioo (-R) R ×ˢ coronaThetaInterval):=(coronaPolar_contDiff hF).continuousOn
  change ContinuousOn ((coronaPolarF F).uncurry ∘ j) coronaThetaInterval
  exact hT.comp hj.continuousOn hMap

/-- The literal angular periodicity cancels the two Wirtinger
contributions after multiplication by r, including r=0. -/
theorem coronaAngularMean_radial_balance {R:ℝ}{F:ℂ→ℂ}
    (hF:ContDiffOn ℝ 1 F (ball 0 R)){r:ℝ}(hr:r∈Ioo (-R) R):
    (r:ℂ)*coronaThetaMean (coronaPolarZ F r)=
      (r:ℂ)*coronaThetaMean (coronaPolarBar F r):=by
  have h:=corona_angular_derivative_zero hF hr
  have hIntA:IntervalIntegrable (coronaPolarZ F r) volume 0 (2*Real.pi):=
    (coronaPolarZ_cont_at_radius hF hr).intervalIntegrable
  have hIntB:IntervalIntegrable (coronaPolarBar F r) volume 0 (2*Real.pi):=
    (coronaPolarBar_cont_at_radius hF hr).intervalIntegrable
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hIntA hIntB,mul_assoc] at h
  have h0: (r:ℂ)*((∫θ in 0..(2*Real.pi),coronaPolarZ F r θ)-
      ∫θ in 0..(2*Real.pi),coronaPolarBar F r θ)=0:=
    (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  have hh: (r:ℂ)*(∫θ in 0..(2*Real.pi),coronaPolarZ F r θ)=
    (r:ℂ)*(∫θ in 0..(2*Real.pi),coronaPolarBar F r θ):=by
    rw [mul_sub,sub_eq_zero] at h0
    exact h0
  unfold coronaThetaMean coronaAngularMean
  simp only [Complex.real_smul]
  calc
    _=((2*Real.pi)⁻¹:ℝ) • ((r:ℂ)*(∫θ in 0..(2*Real.pi),coronaPolarZ F r θ)):=by simp [Complex.real_smul];ring
    _=_:=by rw [hh];simp [Complex.real_smul];ring

lemma coronaMeanZ_scaled {F:ℂ→ℂ}(r:ℝ):
    circleAverage (fun z=>z*wirtingerZ F z) 0 r=
      (r:ℂ)*coronaThetaMean (coronaPolarZ F r):=by
  rw [coronaCircleAverage_polar,←coronaThetaMean_mul]
  change coronaThetaMean (coronaPolarF (fun z=>z*wirtingerZ F z) r)=
    coronaThetaMean (fun θ=>(r:ℂ)*coronaPolarZ F r θ)
  apply coronaThetaMean_congr
  intro θ hθ
  unfold coronaPolarF coronaPolarZ
  ring

/-- Exact real-radial derivative identity used in the weighted
polar integration by parts. The factor r is never divided out. -/
theorem coronaRadialMean_Z_identity {R:ℝ}{F:ℂ→ℂ}
    (hF:ContDiffOn ℝ 1 F (ball 0 R)){r:ℝ}(hr:r∈Ioo (-R) R):
    (r:ℂ)*deriv (circleAverage F 0) r=
      2*circleAverage (fun z=>z*wirtingerZ F z) 0 r:=by
  have h:= (coronaCircleAverage_radial_derivative hF hr).deriv
  rw [h,coronaMeanZ_scaled]
  change (r:ℂ)*coronaThetaMean (fun θ=>coronaPolarZ F r θ+coronaPolarBar F r θ)=_
  rw [coronaThetaMean_add (coronaPolarZ_cont_at_radius hF hr).intervalIntegrable
    (coronaPolarBar_cont_at_radius hF hr).intervalIntegrable,mul_add,
    ←coronaAngularMean_radial_balance hF hr]
  ring


end
end R157
