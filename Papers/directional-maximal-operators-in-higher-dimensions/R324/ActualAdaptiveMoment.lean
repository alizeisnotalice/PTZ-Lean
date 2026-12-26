import R324.ActualAdaptiveVariationBudget
import R324.ActualHeatMaxL2
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}

lemma adaptiveResetSquare_measurable (hm:∀k,Measurable (f k))(c:ℝ)(j:ℕ):
    Measurable (fun x=>adaptiveResetSquare (fun i=>f i x) c j):=by
  unfold adaptiveResetSquare
  split_ifs with hj
  · exact measurable_const
  · let g:=fun x=>f j x-adaptiveHeld (fun i=>f i x) c (j-1)
    have h:Measurable g:=(hm j).sub (adaptiveHeld_measurable hm c _)
    exact Measurable.ite (measurableSet_lt (measurable_const.mul (runningAbsMax_measurable hm j)) h.abs)
      (h.pow_const 2) measurable_const
lemma adaptiveCompletedEnergy_measurable (hm:∀k,Measurable (f k))(c:ℝ)(N:ℕ):
    Measurable (fun x=>adaptiveCompletedEnergy (fun i=>f i x) c N):=by
  unfold adaptiveCompletedEnergy
  exact Finset.measurable_sum _ (fun j _=>adaptiveResetSquare_measurable hm c j)
lemma adaptiveVarEnergy_measurable (hm:∀k,Measurable (f k))(q:ℝ)(N:ℕ):
    Measurable (fun x=>adaptiveVarEnergy (fun i=>f i x) q N):=by
  unfold adaptiveVarEnergy
  exact Measurable.ennreal_tsum (fun m=>measurable_const.mul ((adaptiveCompletedEnergy_measurable hm (adaptiveLevel m) N).ennreal_ofReal))

def adaptiveGeom (q:ℝ):ℝ≥0∞:=∑'m:ℕ,ENNReal.ofReal ((adaptiveLevel m)^(q-2))
lemma adaptiveGeom_ne_top {q:ℝ}(hq:2<q):adaptiveGeom q≠⊤:=by
  let w:ℝ≥0∞:=ENNReal.ofReal ((1/4:ℝ)^(q-2))
  let b:ℝ≥0∞:=ENNReal.ofReal ((1/2:ℝ)^(q-2))
  have hb:b<1:=by
    unfold b
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(1:ℝ)) |>.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
  have h:∀m:ℕ,ENNReal.ofReal ((adaptiveLevel m)^(q-2))=w*b^m:=by
    intro m
    unfold adaptiveLevel b w
    rw [div_eq_mul_inv,Real.mul_rpow (by positivity) (by positivity),ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    rw [←ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
    have hh:((((2:ℝ)⁻¹)^m)^(q-2))=(((1/2:ℝ)^(q-2))^m):=by
      rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)⁻¹),←Real.rpow_natCast (((1/2:ℝ)^(q-2))) m,←Real.rpow_mul (by norm_num:0≤(1/2:ℝ))]
      norm_num
      ring_nf
    rw [hh,show (4:ℝ)⁻¹=1/4 by norm_num,mul_comm]
  unfold adaptiveGeom
  simp_rw [h]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hb)))

lemma actual_adaptive_completed_budget (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c:ℝ}(hM:∀k x,|f k x|≤M)(hc:0≤c)(N:ℕ)
    (hCross:∀k,(∫x,adaptivePending (fun i=>f i x) c k*(f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,f k x*(f (k+1) x-f k x) ∂μ)=0):
    (∫⁻x,ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) c N) ∂μ)≤
      ∫⁻x,ENNReal.ofReal ((f N x)^2) ∂μ:=by
  obtain ⟨hI,hB⟩:=actual_cross_zero_adaptive_energy hm hf hM hc N hCross hCrossF
  have hN:∀x,0≤adaptiveTotalEnergy (fun i=>f i x) c N:=fun x=>add_nonneg (adaptiveCompleted_nonneg _ _ _) (sq_nonneg _)
  have hf2:=integrable_sq_of_bounded (hf N) (hM N)
  refine (lintegral_mono (g:=fun x=>ENNReal.ofReal (adaptiveTotalEnergy (fun i=>f i x) c N)) (fun x=>ENNReal.ofReal_le_ofReal ?_)).trans ?_
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hN),
      ←ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hB

lemma actual_adaptiveVarEnergy_budget (hm:∀k,Measurable (f k))(q:ℝ)(N:ℕ)(B:ℝ≥0∞)
    (hB:∀m,(∫⁻x,ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N) ∂μ)≤B):
    (∫⁻x,adaptiveVarEnergy (fun i=>f i x) q N ∂μ)≤adaptiveGeom q*B:=by
  unfold adaptiveVarEnergy adaptiveGeom
  rw [lintegral_tsum (fun m=>(measurable_const.mul (adaptiveCompletedEnergy_measurable hm (adaptiveLevel m) N).ennreal_ofReal).aemeasurable)]
  simp_rw [lintegral_const_mul _ (adaptiveCompletedEnergy_measurable hm _ N).ennreal_ofReal]
  rw [←ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum (fun m=>mul_le_mul_left' (hB m) _)

def adaptiveMomentC (q:ℝ):ℝ≥0∞:= (ENNReal.ofReal (1024*16^(q-2)))^(2/q)
lemma adaptiveMomentC_ne_top {q:ℝ}(hq:2<q):adaptiveMomentC q≠⊤:=
  ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

lemma actual_adaptive_variation_squared_bound (a:ℕ→ℝ){q:ℝ}(hq:2<q)(N:ℕ):
    (finiteVariationPower (fun i:Time N=>a i.val) q)^(2/q)≤
      adaptiveMomentC q*(ENNReal.ofReal ((runningAbsMax a N)^2)+adaptiveVarEnergy a q N):=by
  have hq0:0<q:=by linarith
  have hq2:0≤q-2:=by linarith
  have hs:0≤2/q:=by positivity
  have hu:0≤(q-2)/q:=div_nonneg hq2 hq0.le
  have hG:=runningAbsMax_nonneg a N
  let G:=ENNReal.ofReal ((runningAbsMax a N)^2)
  let Y:=adaptiveVarEnergy a q N
  have h:=ENNReal.rpow_le_rpow (actual_adaptive_variation_power_bound a hq N) hs
  have hPow: (ENNReal.ofReal (1024*(16*runningAbsMax a N)^(q-2)))^(2/q)
      =adaptiveMomentC q*G^((q-2)/q):=by
    rw [Real.mul_rpow (by norm_num:0≤(16:ℝ)) hG]
    rw [←mul_assoc,ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)),
      ENNReal.mul_rpow_of_nonneg _ _ hs,show (ENNReal.ofReal (1024*16^(q-2)))^(2/q)=adaptiveMomentC q from rfl]
    congr 1
    unfold G
    rw [←ENNReal.ofReal_rpow_of_nonneg hG hq2,←ENNReal.rpow_mul,
      ENNReal.ofReal_pow hG 2,←ENNReal.rpow_natCast (ENNReal.ofReal (runningAbsMax a N)) 2,←ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs,hPow,mul_assoc] at h
  refine h.trans (mul_le_mul_left' ?_ _)
  change G^((q-2)/q)*Y^(2/q)≤G+Y
  calc
    _≤(G+Y)^((q-2)/q)*(G+Y)^(2/q):=mul_le_mul' (ENNReal.rpow_le_rpow le_self_add hu)
      (ENNReal.rpow_le_rpow le_add_self hs)
    _=(G+Y)^((q-2)/q+2/q):=(ENNReal.rpow_add_of_nonneg _ _ hu hs).symm
    _=_:=by rw [show (q-2)/q+2/q=1 by field_simp,ENNReal.rpow_one]

theorem actual_adaptive_variation_L2 (hm:∀k,Measurable (f k)){q:ℝ}(hq:2<q)(N:ℕ)(B:ℝ≥0∞)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^2) ∂μ)≤4*B)
    (hMore:∀m,(∫⁻x,ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N) ∂μ)≤B):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>f i.val x) q)^(2/q) ∂μ)≤
      adaptiveMomentC q*(4+adaptiveGeom q)*B:=by
  refine (lintegral_mono (fun x=>actual_adaptive_variation_squared_bound (fun i=>f i x) hq N)).trans ?_
  rw [lintegral_const_mul _ (((runningAbsMax_measurable hm N).pow_const 2).ennreal_ofReal.add (adaptiveVarEnergy_measurable hm q N)),
    lintegral_add_left ((runningAbsMax_measurable hm N).pow_const 2).ennreal_ofReal]
  exact (mul_le_mul_left' (add_le_add hMax (actual_adaptiveVarEnergy_budget hm q N B hMore)) _).trans_eq (by ring)

end
end R324
