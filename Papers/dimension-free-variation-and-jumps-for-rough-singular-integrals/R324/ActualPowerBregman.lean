import R324.ActualHeatMaxLp
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

def powerPhi (p x:ℝ):ℝ:=|x|^p
def powerGrad (p x:ℝ):ℝ:=p*|x|^(p-2)*x
def powerBregman (p x y:ℝ):ℝ:=powerPhi p y-powerPhi p x-powerGrad p x*(y-x)

lemma powerPhi_hasDerivAt {p:ℝ}(hp:1<p)(x:ℝ):HasDerivAt (powerPhi p) (powerGrad p x) x:=
  hasDerivAt_abs_rpow x hp
lemma powerGrad_pos_eq {p:ℝ}(hp:1<p){x:ℝ}(hx:0≤x):powerGrad p x=p*x^(p-1):=by
  unfold powerGrad
  rw [abs_of_nonneg hx]
  rcases eq_or_lt_of_le hx with h|h
  · rw [←h,mul_zero,Real.zero_rpow (by linarith:p-1≠0),mul_zero]
  · conv_lhs=>rw [mul_assoc,show x^(p-2)*x=x^(p-1) by
      calc
        _=x^(p-2)*x^(1:ℝ):=by rw [Real.rpow_one]
        _=x^(p-2+1):=(Real.rpow_add h _ _).symm
        _=_:=by congr 1;ring]
lemma powerGrad_neg (p x:ℝ):powerGrad p (-x)= -powerGrad p x:=by unfold powerGrad;rw [abs_neg];ring
lemma powerGrad_abs {p:ℝ}(hp:1<p)(x:ℝ):|powerGrad p x|=p*|x|^(p-1):=by
  by_cases h:0≤x
  · rw [powerGrad_pos_eq hp h,abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h _)),abs_of_nonneg h]
  · have hn:0≤-x:=by linarith
    have he:=powerGrad_pos_eq hp hn
    rw [powerGrad_neg] at he
    have hh:powerGrad p x= -(p*(-x)^(p-1)):=by linarith only [he]
    rw [hh,abs_neg,abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hn _)),abs_of_neg (lt_of_not_ge h)]
lemma powerGrad_measurable (p:ℝ):Measurable (powerGrad p):=
  (measurable_const.mul ((measurable_id.abs).pow_const (p-2))).mul measurable_id
lemma powerPhi_measurable (p:ℝ):Measurable (powerPhi p):=measurable_id.abs.pow_const _
lemma powerBregman_nonneg {p:ℝ}(hp:1<p)(x y:ℝ):0≤powerBregman p x y:=by
  have hp0:0<p:=by linarith
  have hp1:0<p-1:=by linarith
  have hXY:powerGrad p x*x=p*|x|^p:=by
    have hN:0≤powerGrad p x*x:=by unfold powerGrad;rw [mul_assoc,mul_assoc,←pow_two];positivity
    calc
      _=|powerGrad p x*x|:=(abs_of_nonneg hN).symm
      _=(p*|x|^(p-1))*|x|:=by rw [abs_mul,powerGrad_abs hp]
      _=_:=by
        rw [mul_assoc]
        congr 1
        calc
          _=|x|^(p-1)*|x|^(1:ℝ):=by rw [Real.rpow_one]
          _=|x|^(p-1+1):=(Real.rpow_add_of_nonneg (abs_nonneg _) hp1.le (by norm_num)).symm
          _=_:=by congr 1;ring
  have hG:powerGrad p x*y≤p*(|x|^(p-1)*|y|):=by
    calc
      _≤|powerGrad p x*y|:=le_abs_self _
      _=_:=by rw [abs_mul,powerGrad_abs hp,mul_assoc]
  have hY:=Real.young_inequality_of_nonneg (abs_nonneg y) (Real.rpow_nonneg (abs_nonneg x) (p-1))
    (Real.HolderConjugate.conjExponent hp)
  rw [←Real.rpow_mul (abs_nonneg x),Real.conjExponent,show (p-1)*(p/(p-1))=p by field_simp [hp1.ne']] at hY
  have hBY:=mul_le_mul_of_nonneg_right hY hp0.le
  have hBy:p*(|x|^(p-1)*|y|)≤|y|^p+(p-1)*|x|^p:=by field_simp at hBY ⊢;nlinarith
  unfold powerBregman powerPhi
  rw [mul_sub,hXY]
  linarith only [hG,hBy]

def lowerPowerCurvature (p G:ℝ):ℝ:=p*(p-1)*G^(p-2)

/-- For 1<p<2, the absolute p-power has a uniform quadratic
Bregman lower bound inside every actual bounded interval, including
segments crossing zero. -/
theorem powerBregman_strong_lower {p G x y:ℝ}(hp:1<p)(hp2:p≤2)(hG:0<G)
    (hx:|x|≤G)(hy:|y|≤G):
    (1/2:ℝ)*lowerPowerCurvature p G*(y-x)^2≤powerBregman p x y:=by
  let K:=lowerPowerCurvature p G
  let g:ℝ→ℝ:=fun t=>powerGrad p t-K*t
  let g0:ℝ→ℝ:=fun t=>p*t^(p-1)-K*t
  have hK:0<K:=by unfold K lowerPowerCurvature;exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hG _)
  have hPos:∀t≥0,g t=g0 t:=fun t ht=>by unfold g g0;rw [powerGrad_pos_eq hp ht]
  have hNeg:∀t,g (-t)= -g t:=fun t=>by unfold g;rw [powerGrad_neg];ring
  have hz:g 0=0:=by unfold g powerGrad;ring
  have hMono0:MonotoneOn g0 (Set.Icc 0 G):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact ((continuous_const.mul (Real.continuous_rpow_const (by linarith:0≤p-1))).sub (continuous_const.mul continuous_id)).continuousOn
    · intro t ht
      have ht':0<t∧t<G:=by simpa only [interior_Icc,Set.mem_Ioo] using ht
      have hd:HasDerivAt g0 (p*((p-1)*t^(p-1-1))-K) t:=by
        unfold g0
        simpa using (((hasDerivAt_id t).rpow_const (p:=p-1) (Or.inl ht'.1.ne')).const_mul p).sub ((hasDerivAt_id t).const_mul K)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht':0<t∧t<G:=by simpa only [interior_Icc,Set.mem_Ioo] using ht
      have hd:HasDerivAt g0 (p*((p-1)*t^(p-1-1))-K) t:=by
        unfold g0
        simpa using (((hasDerivAt_id t).rpow_const (p:=p-1) (Or.inl ht'.1.ne')).const_mul p).sub ((hasDerivAt_id t).const_mul K)
      rw [hd.deriv,show p-1-1=p-2 by ring]
      unfold K lowerPowerCurvature
      have hh:=Real.rpow_le_rpow_of_nonpos ht'.1 ht'.2.le (sub_nonpos.mpr hp2)
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤p*(p-1) from mul_nonneg (by linarith) (by linarith))]
  have hMonoP:MonotoneOn g (Set.Icc 0 G):=by
    intro a ha b hb hab
    rw [hPos a ha.1,hPos b hb.1]
    exact hMono0 ha hb hab
  have hMono:MonotoneOn g (Set.Icc (-G) G):=by
    intro a ha b hb hab
    by_cases ha0:0≤a
    · exact hMonoP ⟨ha0,ha.2⟩ ⟨ha0.trans hab,hb.2⟩ hab
    · by_cases hb0:b≤0
      · have haN:-a∈Set.Icc 0 G:=⟨by linarith,by linarith [ha.1]⟩
        have hbN:-b∈Set.Icc 0 G:=⟨by linarith,by linarith [hb.1]⟩
        have hh:=hMonoP hbN haN (by linarith: -b≤ -a)
        rw [hNeg,hNeg] at hh
        linarith
      · have haN:-a∈Set.Icc 0 G:=⟨by linarith,by linarith [ha.1]⟩
        have hh:=hMonoP (show (0:ℝ)∈Set.Icc 0 G from ⟨le_rfl,hG.le⟩) haN haN.1
        have hw:=hMonoP (show (0:ℝ)∈Set.Icc 0 G from ⟨le_rfl,hG.le⟩) ⟨by linarith,hb.2⟩ (show 0≤b by linarith)
        rw [hz,hNeg] at hh
        rw [hz] at hw
        linarith
  let F:ℝ→ℝ:=fun t=>powerPhi p t-(K/2)*t^2
  have hD:∀t,HasDerivAt F (g t) t:=by
    intro t
    unfold F g
    convert (powerPhi_hasDerivAt hp t).sub (((hasDerivAt_id t).pow 2).const_mul (K/2)) using 1 <;> simp only [id_eq] <;> ring
  have hConv:ConvexOn ℝ (Set.Icc (-G) G) F:=MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun t ht=>(hD t).continuousAt.continuousWithinAt) (fun t ht=>(hD t).differentiableAt.differentiableWithinAt)
    (fun a ha b hb hab=>by rw [(hD a).deriv,(hD b).deriv];exact hMono (interior_subset ha) (interior_subset hb) hab)
  have hxI:x∈Set.Icc (-G) G:=abs_le.mp hx
  have hyI:y∈Set.Icc (-G) G:=abs_le.mp hy
  have hTang:F x+g x*(y-x)≤F y:=by
    rcases lt_trichotomy x y with h|rfl|h
    · have hS:=hConv.le_slope_of_hasDerivAt hxI hyI h (hD x)
      rw [slope_def_field] at hS
      linarith [(le_div_iff₀ (sub_pos.mpr h)).mp hS]
    · simp
    · have hS:=hConv.slope_le_of_hasDerivAt hyI hxI h (hD x)
      rw [slope_def_field] at hS
      linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hS]
  unfold F g at hTang
  unfold powerBregman
  change (1/2:ℝ)*K*(y-x)^2≤_
  nlinarith only [hTang]
end
end R324
