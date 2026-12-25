import R210.RadialBesselMoments
namespace R210.Actual
open MeasureTheory Set Filter Metric Real
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

lemma by0_sq_eq {s:ℝ}(hs:0<s):by0 s^2=s*bessel0 s^2:=by unfold by0;rw [mul_pow,Real.sq_sqrt hs.le]
lemma bp0_bessel1_identity {s:ℝ}(hs:0<s):
    bp0 s+bk*Real.sqrt s*bessel1 s=by0 s/(2*s):=by
  unfold bp0 by0
  have hS:Real.sqrt s≠0:=(Real.sqrt_pos.mpr hs).ne'
  field_simp [hs.ne',hS]
  ring_nf
  rw [Real.sq_sqrt hs.le]

lemma bessel1_scaled_sq {s:ℝ}(hs:0<s):
    bk^2*s*bessel1 s^2≤2*(bp0 s^2)+by0 s^2/(2*s^2):=by
  have H:=bp0_bessel1_identity hs
  have hE:bk*Real.sqrt s*bessel1 s=by0 s/(2*s)-bp0 s:=by linarith
  have hsq: (bk*Real.sqrt s*bessel1 s)^2≤2*(bp0 s^2)+2*(by0 s/(2*s))^2:=by rw [hE];nlinarith [sq_nonneg (by0 s/(2*s)+bp0 s)]
  rw [mul_pow,mul_pow,Real.sq_sqrt hs.le] at hsq
  have he:2*(by0 s/(2*s))^2=by0 s^2/(2*s^2):=by field_simp [hs.ne'];ring
  rwa [he] at hsq

lemma bp0_weighted_sq {s:ℝ}(hs:0<s):
    bp0 s^2/s≤2*bk^2*bessel1 s^2+by0 s^2/(2*s^3):=by
  have H:=bp0_bessel1_identity hs
  have hE:bp0 s=by0 s/(2*s)-bk*Real.sqrt s*bessel1 s:=by linarith
  have hsq: bp0 s^2≤2*(bk*Real.sqrt s*bessel1 s)^2+2*(by0 s/(2*s))^2:=by
    rw [hE];nlinarith [sq_nonneg (by0 s/(2*s)+bk*Real.sqrt s*bessel1 s)]
  apply (div_le_iff₀ hs).mpr
  rw [mul_pow,mul_pow,Real.sq_sqrt hs.le] at hsq
  refine hsq.trans_eq ?_
  field_simp [hs.ne']
  ring

lemma bessel_bounds_from_energy {M:ℝ}(hM:0<M)(hE:∀s:ℝ,1≤s→bEnergy s≤M):
    ∀s:ℝ,1≤s→bessel0 s^2≤3*M/s∧bessel1 s^2≤3*M/s:=by
  intro s hs
  have hsp:0<s:=zero_lt_one.trans_le hs
  obtain ⟨hy,hp,_⟩:=bEnergy_components hM.le s (hE s hs)
  constructor
  · apply (le_div_iff₀ hsp).mpr
    rw [mul_comm,←by0_sq_eq hsp]
    linarith
  · apply (le_div_iff₀ hsp).mpr
    have h1:=bessel1_scaled_sq hsp
    have h2:by0 s^2/(2*s^2)≤M:=by
      apply (div_le_iff₀ (by positivity:0<2*s^2)).mpr
      have H:1≤2*s^2:=by nlinarith [one_le_pow₀ (n:=2) hs]
      exact hy.trans (by simpa using mul_le_mul_of_nonneg_left H hM.le)
    have h3:1≤bk^2:=one_le_pow₀ bk_one
    have h4:=mul_le_mul_of_nonneg_right h3 (mul_nonneg hsp.le (sq_nonneg (bessel1 s)))
    nlinarith

/-- The actual Bessel functions have the exact decay order needed in
the radial test; logarithmic moment lower bounds are obtained without
importing an unformalized oscillatory asymptotic expansion. -/
theorem actual_bessel_log_bounds:
    ∃K c C:ℝ,0<K∧0<c∧0<C∧
      (∀s:ℝ,1≤s→bessel0 s^2≤K/s∧bessel1 s^2≤K/s)∧
      ∀a b:ℝ,1≤a→a≤b→
        c*Real.log (b/a)-C≤(∫s in a..b,bessel1 s^2)∧
        c*Real.log (b/a)-C≤(∫s in a..b,bessel0 s^4*s):=by
  obtain ⟨m,M,hm,hM,hE⟩:=bEnergy_uniform
  have hk:=bk_pos
  let Q:=2*bk^2+1/4
  have hQ:0<Q:=by unfold Q;positivity
  let u:=m/Q
  have hu:0<u:=by unfold u;positivity
  let c:=min (m/(4*bk^2)) (u^2)
  have hc:0<c:=by unfold c;positivity
  let C:=max (M/bk^2) (6*u*M/Q)+1
  have hC:0<C:=by unfold C;positivity
  refine ⟨3*M,c,C,by positivity,hc,hC,bessel_bounds_from_energy hM (fun s hs=>(hE s hs).2),?_⟩
  intro a b ha hab
  have ha0:0<a:=zero_lt_one.trans_le ha
  have hb0:0<b:=ha0.trans_le hab
  have hLog:0≤Real.log (b/a):=Real.log_nonneg ((one_le_div₀ ha0).mpr hab)
  have hV:=bWeighted_virial hm hM hE ha hab
  have hp:ContinuousOn (fun s:ℝ=>bp0 s^2/s) (Ioi 0):=(bp0_cont.pow 2).div continuousOn_id (fun s hs=>(show 0<s from hs).ne')
  have hy:ContinuousOn (fun s:ℝ=>by0 s^2/s) (Ioi 0):=(by0_cont.pow 2).div continuousOn_id (fun s hs=>(show 0<s from hs).ne')
  have hy4:ContinuousOn (fun s:ℝ=>by0 s^4/s) (Ioi 0):=(by0_cont.pow 4).div continuousOn_id (fun s hs=>(show 0<s from hs).ne')
  have hI1:IntervalIntegrable (fun s:ℝ=>2*bk^2*bessel1 s^2) volume a b:=
    pos_interval_integrable (continuousOn_const.mul (bessel1_continuous.pow 2).continuousOn) ha0 hab
  have hI2:IntervalIntegrable (fun s:ℝ=>(M/2)*(1/s^2)) volume a b:=
    pos_interval_integrable (continuousOn_const.mul pos_cont_inv_sq) ha0 hab
  have H1:=intervalIntegral.integral_mono_on hab (pos_interval_integrable hp ha0 hab) (hI1.add hI2) (fun s hs=>by
    have hS:0<s:=ha0.trans_le hs.1
    have hs1:=ha.trans hs.1
    change bp0 s^2/s≤2*bk^2*bessel1 s^2+(M/2)*(1/s^2)
    refine (bp0_weighted_sq hS).trans (add_le_add_left ?_ _)
    have H:by0 s^2≤M:=(bEnergy_components hM.le s (hE s hs1).2).1
    apply (div_le_iff₀ (by positivity:0<2*s^3)).mpr
    have he:M/2*(1/s^2)*(2*s^3)=M*s:=by field_simp [hS.ne'];ring
    rw [he]
    exact H.trans (by simpa using mul_le_mul_of_nonneg_left hs1 hM.le))
  rw [intervalIntegral.integral_add hI1 hI2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H1
  have H2:=mul_le_mul_of_nonneg_left (invsq_integral_le_one ha hab) (show 0≤M/2 by positivity)
  have hJ1:m/(4*bk^2)*Real.log (b/a)-M/bk^2≤(∫s in a..b,bessel1 s^2):=by
    have H:(m*Real.log (b/a)-4*M)/(4*bk^2)≤∫s in a..b,bessel1 s^2:=by
      apply (div_le_iff₀ (by positivity:0<4*bk^2)).mpr
      nlinarith [hV.2,H1,H2]
    convert H using 1 <;> field_simp [bk_pos.ne'] <;> ring
  have hI3:IntervalIntegrable (fun s:ℝ=>2*u*(by0 s^2/s)) volume a b:=
    pos_interval_integrable (continuousOn_const.mul hy) ha0 hab
  have hI4:IntervalIntegrable (fun s:ℝ=>u^2*s⁻¹) volume a b:=
    pos_interval_integrable (continuousOn_const.mul pos_cont_inv) ha0 hab
  have H4:=intervalIntegral.integral_mono_on hab (hI3.sub hI4) (pos_interval_integrable hy4 ha0 hab) (fun s hs=>by
    have hS:=ha0.trans_le hs.1
    change 2*u*(by0 s^2/s)-u^2*s⁻¹≤by0 s^4/s
    apply (le_div_iff₀ hS).mpr
    field_simp [hS.ne']
    nlinarith [sq_nonneg (by0 s^2-u)])
  rw [intervalIntegral.integral_sub hI3 hI4,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_inv_of_pos ha0 hb0] at H4
  have H5:(∫s in a..b,by0 s^4/s)=(∫s in a..b,bessel0 s^4*s):=by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hp:=ha0.trans_le hs.1
    change by0 s^4/s=bessel0 s^4*s
    rw [show by0 s^4=(by0 s^2)^2 by ring,by0_sq_eq hp]
    field_simp [hp.ne']
    ring
  rw [H5] at H4
  have HH:(m*Real.log (b/a)-3*M)/Q≤(∫s in a..b,by0 s^2/s):=by
    apply (div_le_iff₀ hQ).mpr
    simpa [Q,mul_comm] using hV.1
  have HH':=mul_le_mul_of_nonneg_left HH (show 0≤2*u by positivity)
  have hJ0:u^2*Real.log (b/a)-6*u*M/Q≤∫s in a..b,bessel0 s^4*s:=by
    have he:2*u*((m*Real.log (b/a)-3*M)/Q)-u^2*Real.log (b/a)=u^2*Real.log (b/a)-6*u*M/Q:=by
      unfold u;field_simp [hQ.ne'];ring
    rw [←he]
    linarith
  have hc1:c≤m/(4*bk^2):=min_le_left _ _
  have hc0:c≤u^2:=min_le_right _ _
  have hC1:M/bk^2≤C:=(le_max_left _ _).trans (by unfold C;linarith)
  have hC0:6*u*M/Q≤C:=(le_max_right _ _).trans (by unfold C;linarith)
  exact ⟨(sub_le_sub (mul_le_mul_of_nonneg_right hc1 hLog) hC1).trans hJ1,
    (sub_le_sub (mul_le_mul_of_nonneg_right hc0 hLog) hC0).trans hJ0⟩
end
end R210.Actual
