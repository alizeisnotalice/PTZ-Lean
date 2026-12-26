import R339.CSWZGaussianProduct
import R339.CSWZMeasurePartition
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 3000000

lemma gaussian_density_ratio {v:ℝ≥0}(hv:0<v){x y T h:ℝ}
    (hT:0≤T)(hh:0≤h)(hx:|x|≤T)(hy:|y|≤T)(hxy:|x-y|≤h)(hBudget:T*h≤v):
    gaussianPDFReal 0 v x≤Real.exp 1*gaussianPDFReal 0 v y:=by
  have hv':0<(v:ℝ):=by exact_mod_cast hv
  have hDiff:y^2-x^2≤2*T*h:=by
    have h1:|y-x|≤h:=by rw [abs_sub_comm];exact hxy
    have h2:|y+x|≤2*T:=(abs_add_le _ _).trans (by linarith)
    calc
      _=(y-x)*(y+x):=by ring
      _≤|(y-x)*(y+x)|:=le_abs_self _
      _=|y-x| * |y+x|:=abs_mul _ _
      _≤h*(2*T):=mul_le_mul h1 h2 (abs_nonneg _) hh
      _=_:=by ring
  have hExp:-(x^2)/(2*(v:ℝ))≤1+(-(y^2)/(2*(v:ℝ))):=by
    have H: y^2-x^2≤2*(v:ℝ):=hDiff.trans (by linarith)
    calc
      _≤(2*(v:ℝ)-y^2)/(2*(v:ℝ)):=div_le_div_of_nonneg_right (by linarith) (by positivity)
      _=_:=by field_simp [hv'.ne'];ring
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  calc
    _≤(Real.sqrt (2*Real.pi*v))⁻¹*Real.exp (1+(-(y^2)/(2*(v:ℝ)))):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _=_:=by rw [Real.exp_add];ring

lemma gaussian_real_measure_integral {v:ℝ≥0}(hv:0<v)(s:Set ℝ):
    (gaussianReal 0 v s).toReal=∫x in s,gaussianPDFReal 0 v x:=by
  rw [gaussianReal_apply_eq_integral 0 hv.ne',ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

lemma gauss_integral_Ico_const (a b C:ℝ)(hab:a≤b):
    (∫_:ℝ in Ico a b,C)= (b-a)*C:=by rw [setIntegral_const,Real.volume_real_Ico_of_le hab,smul_eq_mul]

lemma gaussian_interval_density_compare {v:ℝ≥0}(hv:0<v){a b c e T:ℝ}
    (hab:a<b)(hce:c≤e)(hac:a≤c)(heb:e≤b)(hT:0≤T)
    (ha: -T≤a)(hb:b≤T)(hBudget:T*(b-a)≤v):
    (gaussianReal 0 v (Ico c e)).toReal≤
      Real.exp 1*((e-c)/(b-a))*(gaussianReal 0 v (Ico a b)).toReal:=by
  rw [gaussian_real_measure_integral hv,gaussian_real_measure_integral hv]
  let p:=gaussianPDFReal 0 v
  let M:=∫y in Ico a b,p y
  have hP (x:ℝ)(hx:x∈Ico c e):p x≤Real.exp 1*M/(b-a):=by
    have hBound:∀y∈Ico a b,p x≤Real.exp 1*p y:=by
      intro y hy
      refine gaussian_density_ratio hv hT (by linarith) ?_ ?_ ?_ hBudget
      · rw [abs_le];constructor <;> linarith [hx.1,hx.2]
      · rw [abs_le];constructor <;> linarith [hy.1,hy.2]
      · rw [abs_le];constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    have H:=setIntegral_mono_on (integrableOn_const (C:=p x) (by simp [Real.volume_Ico]))
      ((integrable_gaussianPDFReal 0 v).restrict.const_mul (Real.exp 1)) measurableSet_Ico hBound
    rw [gauss_integral_Ico_const a b _ hab.le,integral_const_mul] at H
    exact (le_div_iff₀ (by linarith:0<b-a)).mpr (by linarith [H])
  have H:=setIntegral_mono_on (integrable_gaussianPDFReal 0 v).restrict
    (integrableOn_const (C:=Real.exp 1*M/(b-a)) (by simp [Real.volume_Ico])) measurableSet_Ico hP
  rw [gauss_integral_Ico_const c e _ hce] at H
  change _≤Real.exp 1*((e-c)/(b-a))*M
  calc
    _≤(e-c)*(Real.exp 1*M/(b-a)):=H
    _=_:=by ring

/-- Uniform scalar density bound away from the origin, valid
even as the Gaussian variance goes to zero through positive
values. This permits fixed grids avoiding the origin. -/
lemma gaussian_density_away {v:ℝ≥0}(hv:0<v)(x:ℝ)(hx:x≠0):
    gaussianPDFReal 0 v x≤1/|x|:=by
  have hv':0<(v:ℝ):=by exact_mod_cast hv
  let s:=Real.sqrt (v:ℝ)
  have hs:0<s:=Real.sqrt_pos_of_pos hv'
  have hs2:s^2=(v:ℝ):=Real.sq_sqrt hv'.le
  let t:=|x|/s
  have ht:0<t:=div_pos (abs_pos.mpr hx) hs
  have ht2:t^2/2=x^2/(2*(v:ℝ)):=by unfold t;rw [div_pow,sq_abs,hs2];ring
  have hE:t≤Real.exp (t^2/2):=by
    exact (by nlinarith [sq_nonneg (t-1)] : t≤1+t^2/2).trans (by simpa [add_comm] using Real.add_one_le_exp (t^2/2))
  have hExp:Real.exp (-(x^2)/(2*(v:ℝ)))≤1/t:=by
    rw [show -(x^2)/(2*(v:ℝ))= -(t^2/2) by rw [ht2];ring,Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) ht).mpr hE
  have hS:s≤Real.sqrt (2*Real.pi*v):=Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  calc
    _≤s⁻¹*(1/t):=mul_le_mul ((inv_le_inv₀ (Real.sqrt_pos_of_pos (by positivity)) hs).mpr hS) hExp (by positivity) (by positivity)
    _=_:=by unfold t;field_simp [(abs_pos.mpr hx).ne',hs.ne']

/-- Uniform boundary-strip mass at a nonzero grid boundary,
including a zero-variance Gaussian. -/
theorem gaussian_boundary_strip (v:ℝ≥0){a δ η:ℝ}(hη:0<η)(ha:η≤|a|)(hδ:0≤δ)(hδsmall:δ≤η/2):
    (gaussianReal 0 v (Icc (a-δ) (a+δ))).toReal≤4*δ/η:=by
  have hAway:∀x∈Icc (a-δ) (a+δ),η/2≤|x|:=by
    intro x hx
    have hAX:|a-x|≤δ:=by rw [abs_le];constructor <;> linarith [hx.1,hx.2]
    have HA:|a|≤|a-x|+|x|:=by convert abs_add_le (a-x) x using 1;ring
    linarith
  by_cases hv:v=0
  · rw [hv,gaussianReal_zero_var]
    have hNot: (0:ℝ)∉Icc (a-δ) (a+δ):=by
      intro h;have H:=hAway 0 h;simp at H;linarith
    rw [Measure.dirac_apply' _ measurableSet_Icc]
    simp [hNot]
    positivity
  have hv':0<v:=lt_of_le_of_ne (zero_le _) (Ne.symm hv)
  rw [gaussian_real_measure_integral hv']
  have hBound:∀x∈Icc (a-δ) (a+δ),gaussianPDFReal 0 v x≤2/η:=by
    intro x hx
    have hX:0 < |x|:=by linarith [hAway x hx]
    refine (gaussian_density_away hv' x (abs_pos.mp hX)).trans ?_
    rw [one_div,show 2/η=1/(η/2) by ring,one_div]
    exact (inv_le_inv₀ hX (by positivity:0<η/2)).mpr (hAway x hx)
  have H:=setIntegral_mono_on (integrable_gaussianPDFReal 0 v).restrict
    (integrableOn_const (C:=2/η) (by simp [Real.volume_Icc])) measurableSet_Icc hBound
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul] at H
  exact H.trans_eq (by ring)

end
end R339.CSWZ
