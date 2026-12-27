import PlanarFourier.OSTLocalGrid
import PlanarFourier.OSTSingletonEnergy
import PlanarFourier.OSTSameTimeFactors
import PlanarFourier.OSTPacketGramDecay
import Mathlib.MeasureTheory.Integral.MeanInequalities
namespace PlanarFourier.OST
open Set MeasureTheory Finset
open scoped Classical ENNReal BigOperators
open Filter
noncomputable section
set_option maxHeartbeats 2200000

def centerBase (I J:Dyadic):ℝ:=1+|J.center-I.center|/I.len
lemma centerBase_one (I J:Dyadic):1≤centerBase I J:=by unfold centerBase;linarith [div_nonneg (abs_nonneg (J.center-I.center)) I.len_pos.le]
lemma centerBase_pos (I J:Dyadic):0<centerBase I J:=(by norm_num:0<(1:ℝ)).trans_le (centerBase_one ..)

lemma localGrid_centerCompare {ρ:TreeClass}{S:Finset (MultiTile ρ)}{J:Dyadic}
    (hJ:localGridCell S J){P:MultiTile ρ}(hP:P∈S){x:ℝ}(hx:x∈J.cell):
    centerBase P.time J≤2*(1+|x-P.time.center|/P.time.len) ∧
       1+|x-P.time.center|/P.time.len≤2*centerBase P.time J:=by
  have hJc:|x-J.center|≤J.len/2:=by
    unfold Dyadic.center
    change J.lo≤x∧x<J.hi at hx
    rw [J.hi_eq_lo_add] at hx
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have H₁:|J.center-P.time.center|≤|x-P.time.center|+J.len/2:=by
    have H:=abs_add (J.center-x) (x-P.time.center)
    rw [show J.center-x+(x-P.time.center)=J.center-P.time.center from by ring,
      abs_sub_comm J.center x] at H
    linarith
  have H₂:|x-P.time.center|≤|J.center-P.time.center|+J.len/2:=by
    have H:=abs_add (x-J.center) (J.center-P.time.center)
    rw [show x-J.center+(J.center-P.time.center)=x-P.time.center from by ring] at H
    linarith
  have hL:=P.time.len_pos
  unfold centerBase
  rcases le_total J.len P.time.len with h|h
  · constructor
    · have H:|J.center-P.time.center|/P.time.len≤|x-P.time.center|/P.time.len+1/2:=by
        apply (div_le_iff₀ hL).mpr
        rw [add_mul,div_mul_cancel₀ _ hL.ne'];linarith
      linarith [div_nonneg (abs_nonneg (x-P.time.center)) hL.le]
    · have H:|x-P.time.center|/P.time.len≤|J.center-P.time.center|/P.time.len+1/2:=by
        apply (div_le_iff₀ hL).mpr
        rw [add_mul,div_mul_cancel₀ _ hL.ne'];linarith
      linarith [div_nonneg (abs_nonneg (J.center-P.time.center)) hL.le]
  · have hdist:=localGrid_small_distance hJ hP h hx
    have hc:J.center∈J.cell:=by
      unfold Dyadic.center;rw [show J.cell=Ico J.lo (J.lo+J.len) from by rw [Dyadic.cell,J.hi_eq_lo_add]]
      exact ⟨by linarith [J.len_pos],by linarith [J.len_pos]⟩
    have hdistC:=localGrid_small_distance hJ hP h hc
    constructor
    · have HH:|J.center-P.time.center|/P.time.len≤2*(|x-P.time.center|/P.time.len):=by
        apply (div_le_iff₀ hL).mpr;field_simp [hL.ne'];linarith
      linarith
    · have HH:|x-P.time.center|/P.time.len≤2*(|J.center-P.time.center|/P.time.len):=by
        apply (div_le_iff₀ hL).mpr;field_simp [hL.ne'];linarith
      linarith

lemma tileJumpFactor_le_marginal {ρ:TreeClass}{N:ℕ}(P:MultiTile ρ)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{q:ℝ}(hq:0<q){x:ℝ}
    (hm:StrictMono (fun i=>ξ i x)):
    ENNReal.ofReal (‖tileJumpFactor P ξ a x‖^q)≤lowerMarginal (singletonTop P) ξ a q x:=by
  rw [tileJumpFactor_power P hm hq,ENNReal.ofReal_sum_of_nonneg (fun i _=>by split <;> positivity)]
  unfold lowerMarginal
  apply Finset.sum_le_sum
  intro i hi
  rw [singletonTop_band]
  by_cases h:tileSelect P ξ x i
  · simp [h,h.1]
  · simp [h]

lemma tileLocal_densityPower {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{J:Dyadic}
    (hJ:localGridCell S J){P:MultiTile ρ}(hP:P∈S)(hB:P.bounded M)
    {N:ℕ}{E:Set ℝ}(hE:MeasurableSet E)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{q μ:ℝ}(hq:0<q)(hμ:0≤μ)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))
    (hm:∀x,StrictMono (fun i=>ξ i x))
    (hD:cutoffDensityBound S M E ξ a q (μ^q)):
    (∫⁻x in E∩J.cell,ENNReal.ofReal (‖tileJumpFactor P ξ a x‖^q))≤
      ENNReal.ofReal ((2*centerBase P.time J)^4*μ^q*P.time.len):=by
  let W:=singletonTop P
  let C:=2*centerBase P.time J
  have hC:0<C:=by (unfold C; exact mul_pos (by norm_num) (centerBase_pos P.time J))
  have hT:W.admissible M:=singletonTop_admissible hB
  have hne:(fullTree S W).Nonempty:=⟨P,mem_fullTree.mpr ⟨hP,(singletonTop_mem P).1⟩⟩
  have hD':densityMass W E ξ a q≤ENNReal.ofReal (μ^q*P.time.len):=hD W hT hne
  have hpt:∀x∈E∩J.cell,ENNReal.ofReal (‖tileJumpFactor P ξ a x‖^q)≤
      ENNReal.ofReal (C^4)*(densityWeight W x*lowerMarginal W ξ a q x):=by
    intro x hx
    have hbase:1+|x-P.time.center|/P.time.len≤C:=(localGrid_centerCompare hJ hP hx.2).2
    have hweight:1≤ENNReal.ofReal (C^4)*densityWeight W x:=by
      unfold densityWeight
      change 1≤ENNReal.ofReal (C^4)*ENNReal.ofReal ((1+|x-P.time.center|/P.time.len)^(-4:ℝ))
      rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hp:0<1+|x-P.time.center|/P.time.len:=add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) P.time.len_pos.le)
      rw [Real.rpow_neg hp.le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,←div_eq_mul_inv,one_le_div₀ (pow_pos hp 4)]
      exact pow_le_pow_left₀ hp.le hbase 4
    refine (tileJumpFactor_le_marginal P hq (hm x)).trans ?_
    rw [←mul_assoc]
    exact le_mul_of_one_le_left' hweight
  calc
    _≤∫⁻x in E∩J.cell,ENNReal.ofReal (C^4)*(densityWeight W x*lowerMarginal W ξ a q x):=
      lintegral_mono_ae ((ae_restrict_iff' (hE.inter J.cell_measurable)).mpr (Eventually.of_forall hpt))
    _≤∫⁻x in E,ENNReal.ofReal (C^4)*(densityWeight W x*lowerMarginal W ξ a q x):=
      lintegral_mono_set inter_subset_left
    _=ENNReal.ofReal (C^4)*densityMass W E ξ a q:=by
      rw [lintegral_const_mul _ ((densityWeight_measurable W).mul (lowerMarginal_measurable W ξ a q hξ ha))]
      rfl
    _≤_:=by
      refine (mul_le_mul_left' hD' _).trans_eq ?_
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1;ring

lemma tileLocal_holder {ρ:TreeClass}{N:ℕ}{q r μ:ℝ}
    (hqr:q.HolderConjugate r)(hμ:0≤μ)(J:Dyadic)(P:MultiTile ρ)(E:Set ℝ)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))
    (H:(∫⁻x in E∩J.cell,ENNReal.ofReal (‖tileJumpFactor P ξ a x‖^q))≤
      ENNReal.ofReal ((2*centerBase P.time J)^4*μ^q*P.time.len)):
    (∫⁻x in E∩J.cell,ENNReal.ofReal ‖tileJumpFactor P ξ a x‖)≤
      ENNReal.ofReal ((2*centerBase P.time J)^4*μ*P.time.len^(1/q)*J.len^(1/r)):=by
  let C:=2*centerBase P.time J
  have hC:1≤C:=by unfold C;linarith [centerBase_one P.time J]
  have hq:=hqr.pos
  have hr:=hqr.symm.pos
  have hq1:1<q:=hqr.lt
  have hD:volume (E∩J.cell)≤ENNReal.ofReal J.len:=(measure_mono inter_subset_right).trans_eq J.cell_volume
  have hH:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (E∩J.cell)) hqr
      (f:=fun x=>ENNReal.ofReal ‖tileJumpFactor P ξ a x‖) (g:=fun _=>1)
      ((tileJumpFactor_measurable P hξ ha).norm.ennreal_ofReal.aemeasurable) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_one,Measure.restrict_apply MeasurableSet.univ,
    univ_inter] at hH
  have hEq:∀x:ℝ,(ENNReal.ofReal ‖tileJumpFactor P ξ a x‖)^q=ENNReal.ofReal (‖tileJumpFactor P ξ a x‖^q):=
    fun x=>(ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le)
  simp_rw [hEq] at hH
  refine hH.trans ((mul_le_mul' (ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hq.le))
    (ENNReal.rpow_le_rpow hD (one_div_nonneg.mpr hr.le))).trans ?_)
  have hc0:0≤C:=zero_le_one.trans hC
  have hp0:0≤C^4*μ^q:=mul_nonneg (pow_nonneg hc0 4) (Real.rpow_nonneg hμ q)
  have hprod:0≤C^4*μ^q*P.time.len:=mul_nonneg hp0 P.time.len_pos.le
  change (ENNReal.ofReal (C^4*μ^q*P.time.len))^(1/q)*(ENNReal.ofReal J.len)^(1/r)≤_
  rw [ENNReal.ofReal_rpow_of_nonneg hprod (one_div_nonneg.mpr hq.le),
    ENNReal.ofReal_rpow_of_nonneg J.len_pos.le (one_div_nonneg.mpr hr.le),←ENNReal.ofReal_mul (Real.rpow_nonneg hprod _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow hp0 P.time.len_pos.le,Real.mul_rpow (pow_nonneg hc0 4) (Real.rpow_nonneg hμ _),
    ←Real.rpow_mul hμ,show q*(1/q)=1 by field_simp [hq.ne'],Real.rpow_one]
  have H':(C^4)^(1/q)≤C^4:=by
    have H:1/q≤1:=(div_le_one₀ hq).mpr hq1.le
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hC) H).trans_eq (Real.rpow_one _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H' hμ)
    (Real.rpow_nonneg P.time.len_pos.le _)) (Real.rpow_nonneg J.len_pos.le _)

end
end PlanarFourier.OST
