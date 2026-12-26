import R363.ActualChain
import R363.DerivativeBound
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

def rawV (s x r:ℝ):ℝ:=(if r<s then BFun s r x/2 else 1-BFun s r x/2)/r
def rawT (s x r:ℝ):ℝ:=-Real.log (hFun s r x)
def rawVRight (s x r:ℝ):ℝ:=if r=s-|x| ∧ r<s+|x| then 1/(2*r) else rawV s x r

lemma hFun_small {s x r:ℝ} (hs:0<s) (hr:0<r) (h:r≤s-|x|):hFun s r x=1:=by
  have hsr:r≤s:=by linarith [abs_nonneg x]
  rw [hFun_eq_b_mul_m hs hr,mFun_eq_one_of_le hs hr (by rw [abs_of_nonneg (sub_nonneg.mpr hsr)];linarith),mul_one]
  unfold bFun
  rw [min_eq_left ((one_le_div hr).mpr hsr)]

lemma hFun_large {s x r:ℝ} (hs:0<s) (hr:0<r) (h:s+|x|≤r):hFun s r x=s/r:=by
  have hsr:s≤r:=by linarith [abs_nonneg x]
  rw [hFun_eq_b_mul_m hs hr,mFun_eq_one_of_le hs hr (by rw [abs_of_nonpos (sub_nonpos.mpr hsr)];linarith),mul_one]
  unfold bFun
  rw [min_eq_right ((div_le_one hr).mpr hsr)]

lemma hFun_middle {s x r:ℝ} (hs:0<s) (hr:0<r) (ha:s-|x|≤r) (hb:r≤s+|x|) (hp:|x|<s+r):
    hFun s r x=(s+r-|x|)/(2*r):=by
  unfold hFun
  have hsum:|s-r|+2*min s r=s+r:=by
    rcases le_total s r with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h];ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h];ring
  rw [overlapLen_eq_min,min_eq_right (by have h0:|s-r|≤|x|:=abs_le.mpr ⟨by linarith,by linarith⟩;linarith),max_eq_right (by linarith)]

lemma rawV_measurable (s x:ℝ):Measurable (rawV s x):=by
  have hB:Measurable (fun r=>BFun s r x):=by
    unfold BFun isSloping
    exact measurable_const.piecewise ((measurableSet_lt ((continuous_const.sub continuous_id).abs.measurable) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_const.add measurable_id))) measurable_const
  unfold rawV
  exact ((hB.div_const 2).piecewise (measurableSet_lt measurable_id measurable_const) (measurable_const.sub (hB.div_const 2))).div measurable_id

lemma rawV_bounds {s x r:ℝ} (hr:0<r):0≤rawV s x r ∧ rawV s x r≤1/r:=by
  have h0:=BFun_nonneg s r x;have h1:=BFun_le_one s r x
  unfold rawV
  split_ifs <;> constructor
  all_goals try exact div_nonneg (by linarith) hr.le
  all_goals apply div_le_div_of_nonneg_right _ hr.le <;> linarith

lemma rawT_continuousOn {s x a b:ℝ} (hs:0<s) (ha:0<a) (hp:|x|<s+a):
    ContinuousOn (rawT s x) (Icc a b):=by
  have hH:ContinuousOn (fun r=>hFun s r x) (Icc a b):=by
    apply ContinuousOn.div
    · unfold overlapLen
      fun_prop
    · fun_prop
    · intro r hr;have h:=ha.trans_le hr.1; positivity
  exact (hH.log (fun r hr=>(hFun_pos_iff hs (ha.trans_le hr.1)).mpr (by linarith [hr.1]) |>.ne')).neg

lemma rawT_right_deriv_bound {s x r:ℝ} (hs:0<s) (hr:0<r) (hp:|x|<s+r):
    ∃ v:ℝ,HasDerivWithinAt (rawT s x) v (Ioi r) r ∧ v≤rawVRight s x r:=by
  by_cases ha:r<s-|x|
  · have hE:(rawT s x)=ᶠ[𝓝[Ioi r] r] (fun _=>(0:ℝ)):=by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds ha)] with y hy hy2
      simp [rawT,hFun_small hs (hr.trans hy) hy2.le]
    refine ⟨0,(hasDerivAt_const r (0:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hE (by simp [rawT,hFun_small hs hr ha.le]),?_⟩
    rw [rawVRight,if_neg (fun h=>ha.ne h.1)];exact (rawV_bounds hr).1
  by_cases hb:s+|x|≤r
  · have hE:(rawT s x)=ᶠ[𝓝[Ioi r] r] (fun y=>Real.log y-Real.log s):=by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hY:0<y:=hr.trans hy
      unfold rawT
      rw [hFun_large hs hY (hb.trans hy.le),Real.log_div hs.ne' hY.ne'];ring
    have h0:rawT s x r=Real.log r-Real.log s:=by
      unfold rawT;rw [hFun_large hs hr hb,Real.log_div hs.ne' hr.ne'];ring
    refine ⟨r⁻¹,((Real.hasDerivAt_log hr.ne').sub_const (Real.log s)).hasDerivWithinAt.congr_of_eventuallyEq hE h0,?_⟩
    have hsr:s≤r:=by linarith [abs_nonneg x]
    have hB:=BFun_eq_zero_of_plateau (s:=s) (r:=r) (x:=x) (by rw [abs_of_nonpos (sub_nonpos.mpr hsr)];linarith)
    rw [rawVRight,if_neg (fun h=>not_lt.mpr hb h.2),rawV,if_neg (not_lt.mpr hsr),hB];ring_nf;exact le_rfl
  · have ha':s-|x|≤r:=le_of_not_gt ha
    have hb':r<s+|x|:=lt_of_not_ge hb
    have hE:(rawT s x)=ᶠ[𝓝[Ioi r] r] (fun y=>Real.log (2*y)-Real.log (s+y-|x|)):=by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hb')] with y hy hy2
      have hY:0<y:=hr.trans hy
      have hP:|x|<s+y:=by linarith [show r<y from hy]
      unfold rawT
      rw [hFun_middle hs hY (ha'.trans hy.le) hy2.le hP,Real.log_div (by linarith: s+y-|x|≠0) (by positivity:2*y≠0)];ring
    have h0:rawT s x r=Real.log (2*r)-Real.log (s+r-|x|):=by
      unfold rawT
      rw [hFun_middle hs hr ha' hb'.le hp,Real.log_div (by linarith:s+r-|x|≠0) (by positivity:2*r≠0)];ring
    have hD1:HasDerivAt (fun y:ℝ=>Real.log (2*y)) (1/r) r:=by
      convert (((hasDerivAt_id r).const_mul (2:ℝ)).log (by positivity:2*r≠0)) using 1
      field_simp [hr.ne']
    have hD2:HasDerivAt (fun y:ℝ=>Real.log (s+y-|x|)) (1/(s+r-|x|)) r:=by
      convert (((hasDerivAt_id r).const_add s).sub_const |x|).log (by linarith:s+r-|x|≠0) using 1
    refine ⟨1/r-1/(s+r-|x|),(hD1.sub hD2).hasDerivWithinAt.congr_of_eventuallyEq hE h0,?_⟩
    by_cases he:r=s-|x|
    · have hd:s+r-|x|=r+r:=by linarith
      rw [rawVRight,if_pos ⟨he,hb'⟩,hd]
      field_simp [hr.ne'] <;> ring_nf <;> exact le_rfl
    · have hslope:isSloping s r x:=⟨abs_lt.mpr ⟨by linarith,by linarith [lt_of_le_of_ne ha' (Ne.symm he)]⟩,hp⟩
      rw [rawVRight,if_neg (fun h=>he h.1),rawV,BFun_eq_one_of_slope hslope]
      have h:=sloping_deriv_le_half hs hr hslope (show 0≤1/r by positivity)
      have hD:0<s+r-|x|:=by linarith
      have heq:(1/r)*(1-r/(s+r-|x|))=1/r-1/(s+r-|x|):=by field_simp [hr.ne',hD.ne']
      rw [heq] at h
      split_ifs <;> convert h using 1 <;> ring

end
end R363
