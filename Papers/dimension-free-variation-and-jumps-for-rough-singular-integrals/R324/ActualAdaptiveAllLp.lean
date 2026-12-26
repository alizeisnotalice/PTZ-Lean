import R324.ActualAdaptiveBregmanLp
import R324.ActualAdaptiveAboveLp
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000

def heatAdaptiveLpC (p:ℝ):ℝ≥0∞:=if p≤2 then ENNReal.ofReal (2/(p*(p-1)))+heatMaxLpC p else heatAdaptiveHighC (p/2)
lemma heatMaxLpC_ne_top (p:ℝ):heatMaxLpC p≠⊤:=ENNReal.ofReal_ne_top
lemma heatAdaptiveLpC_ne_top (p:ℝ):heatAdaptiveLpC p≠⊤:=by
  unfold heatAdaptiveLpC
  split_ifs
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,heatMaxLpC_ne_top _⟩
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (heatMaxLpC_ne_top _)⟩
theorem actual_heatPath_adaptive_completed_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c p:ℝ}(hM:∀x,|g x|≤M)(hc:0≤c)(hp:1<p):
    (∫⁻z,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^(p/2)) ∂gaussianPathMeasure n s)≤
      heatAdaptiveLpC p*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  unfold heatAdaptiveLpC
  split_ifs with h
  · exact actual_heatPath_adaptive_completed_Lp_below_two s hs hmg hg hM hp h
  · have ht:=actual_heatPath_adaptive_completed_Lp_above_two (n:=n) s hs hmg hg hM hc (r:=p/2) (by linarith)
    rw [show 2*(p/2)=p by ring] at ht
    exact ht

lemma ennreal_rpow_add_coarse (a b:ℝ≥0∞){r:ℝ}(hr:0≤r):
    (a+b)^r≤(2:ℝ≥0∞)^r*(a^r+b^r):=by
  rcases le_total a b with h|h
  · calc
      _≤(b+b)^r:=ENNReal.rpow_le_rpow (add_le_add_right h _) hr
      _=(2:ℝ≥0∞)^r*b^r:=by rw [←two_mul,ENNReal.mul_rpow_of_nonneg _ _ hr]
      _≤_:=mul_le_mul_left' le_add_self _
  · calc
      _≤(a+a)^r:=ENNReal.rpow_le_rpow (add_le_add_left h _) hr
      _=(2:ℝ≥0∞)^r*a^r:=by rw [←two_mul,ENNReal.mul_rpow_of_nonneg _ _ hr]
      _≤_:=mul_le_mul_left' le_self_add _

/-- Splitting geometric weights in half avoids any need for a separate
concave/convex summation proof or an exponent-dependent depth bound. -/
lemma geometric_square_weights_power (v b:ℕ→ℝ≥0∞){r:ℝ}(hr:0<r):
    (∑'m,v m*v m*b m)^r≤(∑'m,v m)^r*(∑'m,(v m)^r*(b m)^r):=by
  let B:=∑'m,(v m)^r*(b m)^r
  have hPt:∀m,v m*b m≤B^(1/r):=by
    intro m
    have h: (v m*b m)^r≤B:=by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
      exact ENNReal.le_tsum (f:=fun i=>v i^r*b i^r) m
    have ht:=ENNReal.rpow_le_rpow h (by positivity:0≤1/r)
    rw [←ENNReal.rpow_mul,show r*(1/r)=1 by field_simp,ENNReal.rpow_one] at ht
    exact ht
  have h:(∑'m,v m*v m*b m)≤(∑'m,v m)*B^(1/r):=by
    rw [←ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun m=>by rw [mul_assoc];exact mul_le_mul_left' (hPt m) _
  refine (ENNReal.rpow_le_rpow h hr.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,←ENNReal.rpow_mul,show 1/r*r=1 by field_simp,ENNReal.rpow_one]

def adaptiveHalfWeight (q:ℝ)(m:ℕ):ℝ≥0∞:=ENNReal.ofReal ((adaptiveLevel m)^((q-2)/2))
lemma adaptiveHalfWeight_sq {q:ℝ}(hq:2<q)(m:ℕ):
    adaptiveHalfWeight q m*adaptiveHalfWeight q m=ENNReal.ofReal ((adaptiveLevel m)^(q-2)):=by
  unfold adaptiveHalfWeight
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (adaptiveLevel_pos m).le _),←Real.rpow_add (adaptiveLevel_pos m)]
  congr 2
  ring
lemma adaptiveHalfWeight_sum (q:ℝ):
    (∑'m,adaptiveHalfWeight q m)=adaptiveGeom (2+(q-2)/2):=by
  unfold adaptiveGeom adaptiveHalfWeight
  congr 1
  funext m
  congr 2
  ring
lemma adaptiveHalfWeight_power_sum (q:ℝ){r:ℝ}(hr:0<r):
    (∑'m,(adaptiveHalfWeight q m)^r)=adaptiveGeom (2+(q-2)/2*r):=by
  unfold adaptiveGeom adaptiveHalfWeight
  congr 1
  funext m
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (adaptiveLevel_pos m).le _) hr.le,←Real.rpow_mul (adaptiveLevel_pos m).le]
  congr 2
  ring

lemma actual_adaptiveVarEnergy_power_budget {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
    (hm:∀k,Measurable (f k)){q r:ℝ}(hq:2<q)(hr:0<r)(N:ℕ)(B:ℝ≥0∞)
    (hB:∀m,(∫⁻x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N)^r) ∂μ)≤B):
    (∫⁻x,(adaptiveVarEnergy (fun i=>f i x) q N)^r ∂μ)≤
      (adaptiveGeom (2+(q-2)/2))^r*adaptiveGeom (2+(q-2)/2*r)*B:=by
  let v:=adaptiveHalfWeight q
  let b:=fun x m=>ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N)
  have he:∀x,adaptiveVarEnergy (fun i=>f i x) q N=∑'m,v m*v m*b x m:=by
    intro x;unfold adaptiveVarEnergy;congr 1;funext m;rw [show v m*v m=ENNReal.ofReal ((adaptiveLevel m)^(q-2)) from adaptiveHalfWeight_sq hq m]
  have hb:∀m,Measurable (fun x=>b x m):=fun m=>(adaptiveCompletedEnergy_measurable hm _ _).ennreal_ofReal
  have hbPow:∀m x,(b x m)^r=ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N)^r):=
    fun m x=>(ENNReal.ofReal_rpow_of_nonneg (adaptiveCompleted_nonneg _ _ _) hr.le)
  have hPt:∀x,(adaptiveVarEnergy (fun i=>f i x) q N)^r≤
      (adaptiveGeom (2+(q-2)/2))^r*(∑'m,(v m)^r*(b x m)^r):=by
    intro x
    rw [he]
    exact (geometric_square_weights_power v (b x) hr).trans_eq (by rw [show (∑'m,v m)=_ from adaptiveHalfWeight_sum q])
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (Measurable.ennreal_tsum fun m=>measurable_const.mul ((hb m).pow_const r)),
    lintegral_tsum (fun m=>(measurable_const.mul ((hb m).pow_const r)).aemeasurable)]
  simp_rw [lintegral_const_mul _ ((hb _).pow_const r),hbPow]
  rw [mul_assoc,←adaptiveHalfWeight_power_sum q hr,←ENNReal.tsum_mul_right]
  exact mul_le_mul_left' (ENNReal.tsum_le_tsum fun m=>mul_le_mul_left' (hB m) _) _

def heatVarLpC (p q:ℝ):ℝ≥0∞:=
  (adaptiveMomentC q)^(p/2)*2^(p/2)*(heatMaxLpC p+
    (adaptiveGeom (2+(q-2)/2))^(p/2)*adaptiveGeom (2+(q-2)/2*(p/2))*heatAdaptiveLpC p)
lemma heatVarLpC_ne_top {p q:ℝ}(hp:1<p)(hq:2<q):heatVarLpC p q≠⊤:=by
  unfold heatVarLpC
  apply ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (adaptiveMomentC_ne_top hq))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)))
  apply ENNReal.add_ne_top.mpr
  refine ⟨heatMaxLpC_ne_top _,?_⟩
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (adaptiveGeom_ne_top (by linarith))) (adaptiveGeom_ne_top (by nlinarith))) (heatAdaptiveLpC_ne_top _)

theorem actual_adaptive_variation_Lp {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
    (hm:∀k,Measurable (f k)){p q:ℝ}(hp:1<p)(hq:2<q)(N:ℕ)(B:ℝ≥0∞)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^p) ∂μ)≤heatMaxLpC p*B)
    (hMore:∀m,(∫⁻x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N)^(p/2)) ∂μ)≤heatAdaptiveLpC p*B):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>f i.val x) q)^(p/q) ∂μ)≤heatVarLpC p q*B:=by
  have hp0:0<p:=by linarith
  let r:=p/2
  let C:=adaptiveMomentC q
  let G:=fun x=>ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^p)
  let Y:=fun x=>(adaptiveVarEnergy (fun i=>f i x) q N)^r
  have hPt:∀x,(finiteVariationPower (fun i:Time N=>f i.val x) q)^(p/q)≤C^r*2^r*(G x+Y x):=by
    intro x
    have h:=ENNReal.rpow_le_rpow (actual_adaptive_variation_squared_bound (fun i=>f i x) hq N) (show 0≤r by unfold r;positivity)
    rw [←ENNReal.rpow_mul,show 2/q*r=p/q by unfold r;ring,ENNReal.mul_rpow_of_nonneg _ _ (show 0≤r by unfold r;positivity)] at h
    refine h.trans (mul_le_mul_left' (ennreal_rpow_add_coarse _ _ (show 0≤r by unfold r;positivity)) _)|>.trans_eq ?_
    have hG:0≤runningAbsMax (fun i=>f i x) N:=runningAbsMax_nonneg _ _
    have he:(ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^2))^r=G x:=by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (show 0≤r by unfold r;positivity),←Real.rpow_natCast,←Real.rpow_mul hG]
      unfold G r
      congr 2
      norm_num
      ring
    rw [he,←mul_assoc]
  have hmG:Measurable G:=((runningAbsMax_measurable hm N).pow_const p).ennreal_ofReal
  have hmY:Measurable Y:=(adaptiveVarEnergy_measurable hm q N).pow_const r
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hmG.add hmY),lintegral_add_left hmG]
  have hy:=actual_adaptiveVarEnergy_power_budget hm hq (r:=r) (by unfold r;positivity) N (heatAdaptiveLpC p*B) hMore
  exact (mul_le_mul_left' (add_le_add hMax hy) _).trans_eq (by unfold heatVarLpC C r;ring)
end
end R324
