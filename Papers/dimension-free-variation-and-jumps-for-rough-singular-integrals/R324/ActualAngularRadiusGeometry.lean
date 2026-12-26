import R324.ActualDimFreeMaxL2
namespace R324
open MeasureTheory Set Filter Finset Complex Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators Interval
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}

lemma radialResponse_self (f:Vec (n+2)→ℂ)(x:Vec (n+2))(u:ℝ)(θ:Vec (n+2)):radialResponse f x u u θ=0:=by
  simp [radialResponse]
lemma radialResponse_bounded_integrableOn {f:Vec (n+2)→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (x θ:Vec (n+2)){u v:ℝ}(hu:0<u):
    IntegrableOn (fun r:ℝ=>r⁻¹ • f (x-r•θ)) (Set.Ioc u v) volume:=by
  have hN:0≤M:=(norm_nonneg (f x)).trans (hM x)
  have hMeas:Measurable (fun r:ℝ=>r⁻¹ • f (x-r • θ)):=measurable_id.inv.smul
    (hmf.comp (measurable_const.sub (measurable_id.smul measurable_const)))
  apply (integrableOn_const (C:=u⁻¹*M) measure_Ioc_lt_top.ne).mono'
    hMeas.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hu.trans hr.1).le)]
  exact mul_le_mul (inv_anti₀ hu hr.1.le) (hM _) (norm_nonneg _) (inv_nonneg.mpr hu.le)
lemma radialResponse_add {f:Vec (n+2)→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (x θ:Vec (n+2)){u v w:ℝ}(hu:0<u)(huv:u≤v)(hvw:v≤w):
    radialResponse f x u v θ+radialResponse f x v w θ=radialResponse f x u w θ:=by
  let g:ℝ→ℂ:=fun r=>r⁻¹ • f (x-r•θ)
  have h1:IntervalIntegrable g volume u v:=by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv];exact radialResponse_bounded_integrableOn hmf hM x θ hu
  have h2:IntervalIntegrable g volume v w:=by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hvw];exact radialResponse_bounded_integrableOn hmf hM x θ (hu.trans_le huv)
  simpa [radialResponse,g,intervalIntegral.integral_of_le huv,intervalIntegral.integral_of_le hvw,
    intervalIntegral.integral_of_le (huv.trans hvw)] using intervalIntegral.integral_add_adjacent_intervals h1 h2
lemma radialResponse_bound_le {f:Vec (n+2)→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (x θ:Vec (n+2)){u v:ℝ}(hu:0<u)(huv:u≤v):
    ‖radialResponse f x u v θ‖≤u⁻¹*M*(v-u):=by
  rcases lt_or_eq_of_le huv with h|rfl
  · exact radialResponse_bound hmf x hu h hM θ
  · simp [radialResponse_self]
lemma angularTruncation_self (Ω f:Vec (n+2)→ℂ)(x:Vec (n+2))(u:ℝ):angularTruncation Ω f u u x=0:=by
  simp [angularTruncation,radialResponse_self]
lemma angularTruncation_integrand_integrable {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)){u v:ℝ}(hu:0<u)(huv:u≤v):
    Integrable (fun θ=>Ω θ*radialResponse f x u v θ) (sphereLaw n):=by
  simpa only [mul_comm] using hΩ.bdd_mul (radialResponse_measurable hmf x u v).aestronglyMeasurable
    ⟨u⁻¹*M*(v-u),fun θ=>radialResponse_bound_le hmf hM x θ hu huv⟩
lemma angularTruncation_add {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)){u v w:ℝ}(hu:0<u)(huv:u≤v)(hvw:v≤w):
    angularTruncation Ω f u v x+angularTruncation Ω f v w x=angularTruncation Ω f u w x:=by
  unfold angularTruncation
  rw [←integral_add (angularTruncation_integrand_integrable hmf hΩ hM x hu huv)
    (angularTruncation_integrand_integrable hmf hΩ hM x (hu.trans_le huv) hvw)]
  apply integral_congr_ae (Eventually.of_forall _)
  intro θ
  rw [←mul_add,radialResponse_add hmf hM x θ hu huv hvw]
lemma angularTruncation_bound {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)){u v:ℝ}(hu:0<u)(huv:u≤v):
    ‖angularTruncation Ω f u v x‖≤u⁻¹*M*(v-u)*(∫θ,‖Ω θ‖ ∂sphereLaw n):=by
  unfold angularTruncation
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono (angularTruncation_integrand_integrable hmf hΩ hM x hu huv).norm (hΩ.norm.const_mul _)
  intro θ
  change ‖Ω θ * radialResponse f x u v θ‖ ≤ u⁻¹*M*(v-u)*‖Ω θ‖
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (radialResponse_bound_le hmf hM x θ hu huv) (norm_nonneg _)

def angularSignedTail (Ω f:Vec (n+2)→ℂ)(r:ℝ)(x:Vec (n+2)):ℂ:=
  if r≤1 then angularTruncation Ω f r 1 x else -angularTruncation Ω f 1 r x
lemma angularSignedTail_sub {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)){u v:ℝ}(hu:0<u)(huv:u≤v):
    angularSignedTail Ω f u x-angularSignedTail Ω f v x=angularTruncation Ω f u v x:=by
  unfold angularSignedTail
  by_cases h:v≤1
  · rw [if_pos (huv.trans h),if_pos h,←angularTruncation_add hmf hΩ hM x hu huv h]
    ring
  · rw [if_neg h]
    by_cases h':u≤1
    · rw [if_pos h',←angularTruncation_add hmf hΩ hM x hu h' (le_of_not_ge h)]
      ring
    · rw [if_neg h',←angularTruncation_add hmf hΩ hM x (by norm_num:0<(1:ℝ)) (le_of_not_ge h') huv]
      ring
lemma angularSignedTail_bound_sub {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)){u v:ℝ}(hu:0<u)(hv:0<v):
    ‖angularSignedTail Ω f u x-angularSignedTail Ω f v x‖≤
      (min u v)⁻¹*M*(∫θ,‖Ω θ‖ ∂sphereLaw n)*|u-v|:=by
  rcases le_total u v with h|h
  · rw [angularSignedTail_sub hmf hΩ hM x hu h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    exact (angularTruncation_bound hmf hΩ hM x hu h).trans_eq (by ring)
  · rw [norm_sub_rev,angularSignedTail_sub hmf hΩ hM x hv h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (angularTruncation_bound hmf hΩ hM x hv h).trans_eq (by ring)

theorem actual_angularSignedTail_continuousOn {Ω f:Vec (n+2)→ℂ}(hmf:Measurable f)(hΩ:Integrable Ω (sphereLaw n))
    {M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)):
    ContinuousOn (fun r:ℝ=>angularSignedTail Ω f r x) (Set.Ioi 0):=by
  intro r hr
  have hr0:0<r:=hr
  have hMn:0≤M:=(norm_nonneg (f x)).trans (hM x)
  let C:ℝ:=(r/2)⁻¹*M*(∫θ,‖Ω θ‖ ∂sphereLaw n)
  have hC:0≤C:=by unfold C;positivity
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let δ:=min (r/2) (ε/(C+1))
  have hδ:0<δ:=lt_min (by positivity) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro t ht hdist
  have ht0:0<t:=ht
  have hclose:|t-r|<r/2:=by rw [Real.dist_eq] at hdist;exact hdist.trans_le (min_le_left _ _)
  have hmin:r/2 ≤ min t r:=le_min (by linarith [(abs_lt.mp hclose).1]) (by linarith)
  rw [dist_eq_norm]
  refine (angularSignedTail_bound_sub hmf hΩ hM x ht0 hr0).trans_lt ?_
  have hInv: (min t r)⁻¹≤(r/2)⁻¹:=inv_anti₀ (by positivity) hmin
  have h1:(min t r)⁻¹*M*(∫θ,‖Ω θ‖ ∂sphereLaw n)*|t-r|≤C*|t-r|:=by
    unfold C
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hInv hMn) (integral_nonneg fun _=>norm_nonneg _)) (abs_nonneg _)
  refine h1.trans_lt ?_
  rw [Real.dist_eq] at hdist
  have hD:|t-r|<ε/(C+1):=hdist.trans_le (min_le_right _ _)
  have hh: (C+1)*|t-r|<ε:=by
    have h:= (lt_div_iff₀ (by positivity:0<C+1)).1 hD
    simpa only [mul_comm] using h
  nlinarith only [hh,abs_nonneg (t-r)]
end
end R324
