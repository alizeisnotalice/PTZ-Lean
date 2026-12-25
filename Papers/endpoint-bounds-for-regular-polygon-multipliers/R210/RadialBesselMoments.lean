import R210.RadialBesselEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals
namespace R210.Actual
open MeasureTheory Set Filter Metric Real
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

lemma by0_cont:ContinuousOn by0 (Ioi 0):=(Real.continuous_sqrt.mul bessel0_continuous).continuousOn
lemma bp0_cont:ContinuousOn bp0 (Ioi 0):=by
  unfold bp0
  apply ContinuousOn.sub
  · exact bessel0_continuous.continuousOn.div (by fun_prop) (fun s hs=>mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hs).ne')
  · exact continuousOn_const.mul (Real.continuous_sqrt.mul bessel1_continuous).continuousOn
lemma bFlux_cont:ContinuousOn bFlux (Ioi 0):=by unfold bFlux;exact by0_cont.mul bp0_cont
lemma pos_interval_integrable {f:ℝ→ℝ}(hf:ContinuousOn f (Ioi 0)){a b:ℝ}(ha:0<a)(hab:a≤b):
    IntervalIntegrable f volume a b:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf.mono fun _ hs=>ha.trans_le hs.1

lemma pos_cont_inv:ContinuousOn (fun s:ℝ=>s⁻¹) (Ioi 0):=continuousOn_id.inv₀ (fun s hs=>(show 0<s from hs).ne')
lemma pos_cont_inv_sq:ContinuousOn (fun s:ℝ=>1/s^2) (Ioi 0):=
  continuousOn_const.div (continuousOn_id.pow 2) (fun s hs=>pow_ne_zero _ (show 0<s from hs).ne')

lemma bEnergy_components {M:ℝ}(hM:0≤M)(s:ℝ)(hs:bEnergy s≤M):
    by0 s^2≤M∧bp0 s^2≤M∧|bFlux s|≤M:=by
  have hk:1≤bk^2:=one_le_pow₀ bk_one
  have H:=mul_le_mul_of_nonneg_right hk (sq_nonneg (by0 s))
  unfold bEnergy at hs
  refine ⟨by nlinarith [sq_nonneg (bp0 s)],by nlinarith [mul_nonneg (sq_nonneg bk) (sq_nonneg (by0 s))],(bFlux_bound s).trans hs⟩

lemma invsq_integral_le_one {a b:ℝ}(ha:1≤a)(hab:a≤b):
    (∫s in a..b,1/s^2)≤1:=by
  have ha0:0<a:=zero_lt_one.trans_le ha
  have hb0:0<b:=ha0.trans_le hab
  have hD:∀s∈uIcc a b,HasDerivAt (fun s:ℝ=> -s⁻¹) (1/s^2) s:=by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have h:= (hasDerivAt_inv (ha0.trans_le hs.1).ne').neg
    simpa only [neg_neg,one_div] using h
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt hD (pos_interval_integrable pos_cont_inv_sq ha0 hab)
  rw [H]
  have H1:a⁻¹≤1:=(inv_le_one₀ ha0).mpr ha
  linarith [inv_nonneg.mpr hb0.le]

def bW(s:ℝ):ℝ:=(bp0 s^2-(bk^2+1/(4*s^2))*by0 s^2)/s
lemma bW_cont:ContinuousOn bW (Ioi 0):=by
  unfold bW
  refine ContinuousOn.div ?_ (continuousOn_id (s:=Ioi (0:ℝ))) (fun s hs=>(show 0<s from hs).ne')
  have C:ContinuousOn (fun s:ℝ=>bk^2+1/(4*s^2)) (Ioi 0):=continuousOn_const.add
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      (fun s hs=>mul_ne_zero (by norm_num) (pow_ne_zero _ (show 0<s from hs).ne')))
  exact (bp0_cont.pow 2).sub (C.mul (by0_cont.pow 2))

lemma bWeighted_flux_identity {a b:ℝ}(ha:1≤a)(hab:a≤b):
    (∫s in a..b,bW s)=bFlux b/b-bFlux a/a+∫s in a..b,bFlux s/s^2:=by
  have ha0:0<a:=zero_lt_one.trans_le ha
  have hD:∀s∈uIcc a b,HasDerivAt (fun s=>bFlux s/s) (bW s-bFlux s/s^2) s:=by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hp:=ha0.trans_le hs.1
    convert (bFlux_deriv hp).div (hasDerivAt_id s) hp.ne' using 1
    unfold bW
    field_simp [hp.ne']
    ring
  have hQ:ContinuousOn (fun s=>bFlux s/s^2) (Ioi 0):=
    bFlux_cont.div (continuousOn_id.pow 2) (fun s hs=>pow_ne_zero _ (show 0<s from hs).ne')
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt hD (pos_interval_integrable (bW_cont.sub hQ) ha0 hab)
  rw [intervalIntegral.integral_sub (pos_interval_integrable bW_cont ha0 hab) (pos_interval_integrable hQ ha0 hab)] at H
  linarith

lemma bWeighted_flux_bound {M:ℝ}(hM:0≤M)(hE:∀s:ℝ,1≤s→bEnergy s≤M)
    {a b:ℝ}(ha:1≤a)(hab:a≤b):
    |∫s in a..b,bW s|≤3*M:=by
  have ha0:0<a:=zero_lt_one.trans_le ha
  have hb0:0<b:=ha0.trans_le hab
  have hBounds:∀s:ℝ,1≤s→|bFlux s|≤M:=fun s hs=>(bFlux_bound s).trans (hE s hs)
  have hA:|bFlux a/a|≤M:=by rw [abs_div,abs_of_pos ha0];exact (div_le_iff₀ ha0).mpr ((hBounds _ ha).trans (by nlinarith))
  have hB:|bFlux b/b|≤M:=by rw [abs_div,abs_of_pos hb0];exact (div_le_iff₀ hb0).mpr ((hBounds _ (ha.trans hab)).trans (by nlinarith [mul_le_mul_of_nonneg_left (ha.trans hab) hM]))
  have hQ:ContinuousOn (fun s:ℝ=>bFlux s/s^2) (Ioi 0):=
    bFlux_cont.div (continuousOn_id.pow 2) (fun s hs=>pow_ne_zero _ (show 0<s from hs).ne')
  have hAbs:|∫s in a..b,bFlux s/s^2|≤M:=by
    have hh:=intervalIntegral.norm_integral_le_integral_norm (f:=fun s:ℝ=>bFlux s/s^2) (μ:=volume) hab
    rw [Real.norm_eq_abs] at hh
    refine hh.trans ?_
    have hI:=intervalIntegral.integral_mono_on hab (pos_interval_integrable hQ.norm ha0 hab)
      (pos_interval_integrable (continuousOn_const.mul pos_cont_inv_sq) ha0 hab) (fun s hs=>by
        simp only [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (ha0.trans_le hs.1)]
        have H:=hBounds s (ha.trans hs.1)
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right H (by positivity))
    refine hI.trans ?_
    rw [intervalIntegral.integral_const_mul]
    simpa using mul_le_mul_of_nonneg_left (invsq_integral_le_one ha hab) hM
  rw [bWeighted_flux_identity ha hab]
  exact (abs_add_le _ _).trans ((add_le_add (abs_sub _ _ |>.trans (add_le_add hB hA)) hAbs).trans_eq (by ring))

lemma bWeighted_virial {m M:ℝ}(hm:0<m)(hM:0<M)(hE:∀s:ℝ,1≤s→m≤bEnergy s∧bEnergy s≤M)
    {a b:ℝ}(ha:1≤a)(hab:a≤b):
    m*Real.log (b/a)-3*M≤(2*bk^2+1/4)*(∫s in a..b,by0 s^2/s) ∧
    m*Real.log (b/a)-3*M≤2*(∫s in a..b,bp0 s^2/s):=by
  have ha0:0<a:=zero_lt_one.trans_le ha
  have hb0:0<b:=ha0.trans_le hab
  have hy:ContinuousOn (fun s:ℝ=>by0 s^2/s) (Ioi 0):=(by0_cont.pow 2).div continuousOn_id (fun s hs=>(show 0<s from hs).ne')
  have hp:ContinuousOn (fun s:ℝ=>bp0 s^2/s) (Ioi 0):=(bp0_cont.pow 2).div continuousOn_id (fun s hs=>(show 0<s from hs).ne')
  have hmi:IntervalIntegrable (fun s:ℝ=>m*s⁻¹) volume a b:=pos_interval_integrable (continuousOn_const.mul pos_cont_inv) ha0 hab
  have hml:(∫s in a..b,m*s⁻¹)=m*Real.log (b/a):=by rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha0 hb0]
  have hWi:=pos_interval_integrable bW_cont ha0 hab
  have hyi:IntervalIntegrable (fun s:ℝ=>(2*bk^2+1/4)*(by0 s^2/s)) volume a b:=pos_interval_integrable (continuousOn_const.mul hy) ha0 hab
  have hpi:IntervalIntegrable (fun s:ℝ=>2*(bp0 s^2/s)) volume a b:=pos_interval_integrable (continuousOn_const.mul hp) ha0 hab
  have hF:=abs_le.mp (bWeighted_flux_bound hM.le (fun s hs=>(hE s hs).2) ha hab)
  have H1:=intervalIntegral.integral_mono_on hab hmi (hWi.add hyi) (fun s hs=>by
    have hS:0<s:=ha0.trans_le hs.1
    have hs1:=ha.trans hs.1
    have H:1/(4*s^2)≤1/4:=by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      nlinarith [one_le_pow₀ (n:=2) hs1]
    have hE1:= (hE s hs1).1
    change m*s⁻¹≤bW s+(2*bk^2+1/4)*(by0 s^2/s)
    have h1:m/s≤bEnergy s/s:=div_le_div_of_nonneg_right hE1 hS.le
    have he:bW s+(2*bk^2+1/(4*s^2))*(by0 s^2/s)=bEnergy s/s:=by unfold bW bEnergy;ring
    change m/s≤bW s+(2*bk^2+1/4)*(by0 s^2/s)
    rw [←he] at h1
    refine h1.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _))
  have H2:=intervalIntegral.integral_mono_on hab hmi (hpi.sub hWi) (fun s hs=>by
    have hS:0<s:=ha0.trans_le hs.1
    have h1:m/s≤bEnergy s/s:=div_le_div_of_nonneg_right (hE s (ha.trans hs.1)).1 hS.le
    change m*s⁻¹≤2*(bp0 s^2/s)-bW s
    change m/s≤2*(bp0 s^2/s)-bW s
    refine h1.trans ?_
    rw [show 2*(bp0 s^2/s)-bW s=bEnergy s/s+(1/(4*s^2))*by0 s^2/s by unfold bW bEnergy;ring]
    exact le_add_of_nonneg_right (by positivity))
  rw [hml,intervalIntegral.integral_add hWi hyi,intervalIntegral.integral_const_mul] at H1
  rw [hml,intervalIntegral.integral_sub hpi hWi,intervalIntegral.integral_const_mul] at H2
  constructor <;> linarith [hF.1,hF.2]

end
end R210.Actual
