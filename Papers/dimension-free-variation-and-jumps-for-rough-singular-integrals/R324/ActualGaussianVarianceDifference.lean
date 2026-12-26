import R324.ActualHeatAnnulusCommute
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
def gaussianRadialPDF (t r:ℝ):ℝ:=(2*π*t)⁻¹*Real.exp (-r/(2*t))
lemma gaussianRadialPDF_nonneg {t:ℝ}(ht:0≤t)(r:ℝ):0≤gaussianRadialPDF t r:=by unfold gaussianRadialPDF;positivity
lemma gaussianRadialPDF_pos {t:ℝ}(ht:0<t)(r:ℝ):0<gaussianRadialPDF t r:=by unfold gaussianRadialPDF;positivity
lemma gaussianRadialPDF_ratio_left {u v r:ℝ}(hu:0<u)(hv:u≤v):
    gaussianRadialPDF u r=gaussianRadialPDF (2*v) r*
      (2*(1+(v-u)/u)*Real.exp (-r/(4*v))*Real.exp (-2*((v-u)/u)*(r/(4*v)))):=by
  have hv0:0<v:=hu.trans_le hv
  have hπ:π≠0:=Real.pi_pos.ne'
  unfold gaussianRadialPDF
  have hc:(2*π*(2*v))⁻¹*(2*(1+(v-u)/u))=(2*π*u)⁻¹:=by field_simp [hu.ne',hv0.ne',hπ] <;> ring
  calc
    _=(2*π*u)⁻¹*(Real.exp (-r/(2*(2*v)))*Real.exp (-r/(4*v))*Real.exp (-2*((v-u)/u)*(r/(4*v)))):=by
      rw [←Real.exp_add,←Real.exp_add]
      congr 2
      field_simp [hu.ne',hv0.ne'] <;> ring
    _=((2*π*(2*v))⁻¹*(2*(1+(v-u)/u)))*(Real.exp (-r/(2*(2*v)))*Real.exp (-r/(4*v))*Real.exp (-2*((v-u)/u)*(r/(4*v)))):=by rw [hc]
    _=_:=by ring
lemma gaussianRadialPDF_ratio_right {v r:ℝ}(hv:0<v):
    gaussianRadialPDF v r=gaussianRadialPDF (2*v) r*(2*Real.exp (-r/(4*v))):=by
  unfold gaussianRadialPDF
  rw [show -r/(2*v)=-r/(2*(2*v))+(-r/(4*v)) by field_simp;ring,Real.exp_add]
  field_simp [hv.ne',Real.pi_pos.ne'] <;> ring
lemma exp_neg_deficit {x:ℝ}(hx:0≤x):1-Real.exp (-x)≤x:=by
  linarith [Real.add_one_le_exp (-x)]
lemma nonneg_mul_exp_neg_le_one {x:ℝ}(hx:0≤x):x*Real.exp (-x)≤1:=by
  rw [Real.exp_neg,←div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).2 (by linarith [Real.add_one_le_exp x])
/-- True Gaussian density difference, with linear relative variance
loss and a single broadened Gaussian. No derivative premise. -/
theorem actual_gaussianRadialPDF_difference {u v r:ℝ}(hu:0<u)(hv:u≤v)(hr:0≤r):
    |gaussianRadialPDF u r-gaussianRadialPDF v r|≤6*((v-u)/u)*gaussianRadialPDF (2*v) r:=by
  have hv0:0<v:=hu.trans_le hv
  let d:ℝ:=(v-u)/u
  let z:ℝ:=r/(4*v)
  have hd:0≤d:=div_nonneg (sub_nonneg.mpr hv) hu.le
  have hz:0≤z:=div_nonneg hr (by positivity)
  let a:=Real.exp (-2*d*z)
  let b:=Real.exp (-z)
  have ha:0≤a:=Real.exp_nonneg _
  have hb:0≤b:=Real.exp_nonneg _
  have ha1:a≤1:=Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hd hz])
  have hb1:b≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have hDef:1-a≤2*d*z:=by unfold a;simpa [neg_mul] using exp_neg_deficit (show 0≤2*d*z by positivity)
  have hA:|(1+d)*a-1|≤d+2*d*z:=by
    rw [show (1+d)*a-1=d*a+(a-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hd ha),abs_of_nonpos (sub_nonpos.mpr ha1)]
    have hDa:=mul_le_mul_of_nonneg_left ha1 hd
    linarith
  have hB:z*b≤1:=nonneg_mul_exp_neg_le_one hz
  have hC:0≤gaussianRadialPDF (2*v) r:=gaussianRadialPDF_nonneg (by positivity) _
  rw [gaussianRadialPDF_ratio_left hu hv,gaussianRadialPDF_ratio_right hv0]
  rw [show -r/(4*v)=-z by unfold z;ring]
  change |gaussianRadialPDF (2*v) r*(2*(1+d)*b*a)-gaussianRadialPDF (2*v) r*(2*b)|≤_
  rw [show gaussianRadialPDF (2*v) r*(2*(1+d)*b*a)-gaussianRadialPDF (2*v) r*(2*b)=
    (2*b*gaussianRadialPDF (2*v) r)*((1+d)*a-1) by ring,
    abs_mul,abs_of_nonneg (by positivity:0≤2*b*gaussianRadialPDF (2*v) r)]
  refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_
  have he:2*b*(d+2*d*z)≤6*d:=by
    have hbD:=mul_le_mul_of_nonneg_right hb1 hd
    have hzD:=mul_le_mul_of_nonneg_right hB hd
    nlinarith only [hbD,hzD]
  calc
    _=gaussianRadialPDF (2*v) r*(2*b*(d+2*d*z)):=by ring
    _≤gaussianRadialPDF (2*v) r*(6*d):=mul_le_mul_of_nonneg_left he hC
    _=_:=by unfold d;ring
end
end R324
