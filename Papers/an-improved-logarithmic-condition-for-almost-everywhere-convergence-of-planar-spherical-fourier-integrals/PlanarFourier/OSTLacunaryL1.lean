import PlanarFourier.OSTLacunaryGeometry
namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2300000

lemma marginal_root_holder {ρ:TreeClass}{N:ℕ}{q r μ:ℝ}
    (hqr:q.HolderConjugate r)(hμ:0≤μ)(B:Finset (MultiTile ρ))(J:Dyadic)
    (E:Set ℝ)(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))
    (H:(∫⁻x in E∩J.cell,longMarginal B J ξ a q x)≤ENNReal.ofReal (4*9^4*μ^q*J.len)):
    (∫⁻x in E∩J.cell,(longMarginal B J ξ a q x)^(1/q))≤ENNReal.ofReal ((4*9^4)*μ*J.len):=by
  let F:=longMarginal B J ξ a q
  have hJl:=J.len_pos
  have hq:=hqr.pos
  have hr:=hqr.symm.pos
  have hvol:volume (E∩J.cell)≤ENNReal.ofReal J.len:=(measure_mono inter_subset_right).trans_eq J.cell_volume
  have hH:=ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (E∩J.cell)) hqr
      (f:=fun x=>F x^(1/q)) (g:=fun _=>1)
      (ENNReal.continuous_rpow_const.measurable.comp (longMarginal_measurable B J ξ a q hξ ha)).aemeasurable
      measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_one,
    Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at hH
  have hpow:(1/q)*q=1:=by field_simp [hq.ne']
  simp_rw [←ENNReal.rpow_mul,hpow,ENNReal.rpow_one] at hH
  refine hH.trans ((mul_le_mul' (ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hq.le))
    (ENNReal.rpow_le_rpow hvol (one_div_nonneg.mpr hr.le))).trans ?_)
  let K:ℝ:=4*9^4
  have hK:1≤K:=by norm_num [K]
  rw [ENNReal.ofReal_rpow_of_nonneg (show 0≤K*μ^q*J.len by positivity) (one_div_nonneg.mpr hq.le),
    ENNReal.ofReal_rpow_of_nonneg J.len_pos.le (one_div_nonneg.mpr hr.le),
    ←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by positivity) J.len_pos.le,Real.mul_rpow (by positivity) (Real.rpow_nonneg hμ _),
    ←Real.rpow_mul hμ,show q*(1/q)=1 by field_simp [hq.ne'],Real.rpow_one]
  have hsum:1/q+1/r=1:=by simpa only [one_div] using hqr.inv_add_inv_eq_one
  rw [show (K^(1/q)*μ*J.len^(1/q))*J.len^(1/r)=(K^(1/q)*μ)*(J.len^(1/q)*J.len^(1/r)) by ring,
    ←Real.rpow_add J.len_pos,hsum,Real.rpow_one]
  have HK:K^(1/q)≤K:=(Real.rpow_le_rpow_of_exponent_le hK ((div_le_one₀ hq).mpr hqr.lt.le)).trans_eq (Real.rpow_one K)
  gcongr

lemma actual_lacunary_long_point (A:ℝ)(hA:0<A)
    (hpacket:∀ρ:TreeClass,∀P:MultiTile ρ,∀x:ℝ,
      ‖tilePhysical P x‖≤A/(Real.sqrt P.time.len*(1+|x-P.time.center|/P.time.len)^12))
    {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{M:ℤ}{J:Dyadic}
    (hsep:separated S)(hB:B⊆fullTree S T)(hlac:∀P∈B,modeContains .lacunary P T)
    (hbounded:∀P∈S,P.bounded M)
    {N:ℕ}{ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{q e:ℝ}(hq:0<q)(he:0≤e)
    (c:MultiTile ρ→ℂ)(hC:energyBound S M (fun P=>‖c P‖^2) e)
    (x:ℝ)(hmono:StrictMono (fun i=>ξ i x)):
    ENNReal.ofReal ‖tileOutput (longTiles B J) ξ a c x‖≤
      ENNReal.ofReal ((2:ℝ)^4*weightMass 4*A*e)*(longMarginal B J ξ a q x)^(1/q):=by
  let F:=longTiles B J
  have hFB:F⊆B:=fun P hp=>(mem_filter.mp hp).1
  have hFS:F⊆fullTree S T:=hFB.trans hB
  have hPmem:∀P∈F,P∈S∧treeMember P T:=fun P hP=>mem_fullTree.mp (hFS hP)
  by_cases hsel:∃P∈F,∃i:Fin N,tileSelect P ξ x i
  · obtain ⟨P,hP,i,hi⟩:=hsel
    let G:=F.filter (fun Q=>Q.time.scale=P.time.scale)
    have hrow:=tree_time_weight_row P.time.scale x hsep hFS
    have H:∀Q∈F,‖c Q*tilePhysical Q x*tileJumpFactor Q ξ a x‖≤
      if Q.time.scale=P.time.scale then A*e*‖a i x‖*packetWeight 4 P.time.len x Q.time.center else 0:=by
      intro Q hQ
      by_cases hQsel:∃j:Fin N,tileSelect Q ξ x j
      · obtain ⟨j,hj⟩:=hQsel
        have huniq:=lacunary_selected_unique hsep (hPmem Q hQ).1 (hPmem P hP).1
          (hPmem Q hQ).2 (hPmem P hP).2 (hlac Q (hFB hQ)) (hlac P (hFB hP)) hmono hj hi
        rcases huniq with ⟨hij,hscale⟩
        rw [if_pos hscale,tileJumpFactor_eq Q hmono hj,hij]
        have hc:=localCoeff_abs he hC (hPmem Q hQ).1 (hbounded Q (hPmem Q hQ).1)
        have hφ:=hpacket ρ Q x
        let L:=Q.time.len
        have hL:0<L:=Q.time.len_pos
        have hS:=Real.sqrt_pos.2 hL
        have hLen:Q.time.len=P.time.len:=by simp [Dyadic.len,hscale]
        have hD:1≤1+|x-Q.time.center|/L:=by linarith [div_nonneg (abs_nonneg (x-Q.time.center)) hL.le]
        have hpow:packetWeight 12 L x Q.time.center≤packetWeight 4 L x Q.time.center:=by
          unfold packetWeight
          rw [abs_sub_comm Q.time.center x]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hD (by norm_num))
        have hprod:‖c Q‖*‖tilePhysical Q x‖≤A*e*packetWeight 12 L x Q.time.center:=by
          refine (mul_le_mul hc hφ (norm_nonneg _) (by positivity)).trans_eq ?_
          unfold packetWeight
          rw [abs_sub_comm Q.time.center x]
          change e*Real.sqrt L*(A/(Real.sqrt L*(1+|x-Q.time.center|/L)^12))=_
          field_simp [hS.ne',show (1+|x-Q.time.center|/L)≠0 by positivity];ring
        rw [norm_mul,norm_mul,←hLen]
        have H':=mul_le_mul_of_nonneg_right (hprod.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (norm_nonneg (a i x))
        simpa [mul_assoc,mul_left_comm,mul_comm] using H'
      · have hz:tileJumpFactor Q ξ a x=0:=tileJumpFactor_zero Q (fun j h=>hQsel ⟨j,h⟩)
        rw [hz,mul_zero,norm_zero]
        split_ifs <;> (have hw:=packetWeight_nonneg 4 P.time.len_pos x Q.time.center; positivity)
    have hnorm:‖tileOutput F ξ a c x‖≤((2:ℝ)^4*weightMass 4*A*e)*‖a i x‖:=by
      calc
        _≤∑Q∈F,‖c Q*tilePhysical Q x*tileJumpFactor Q ξ a x‖:=norm_sum_le _ _
        _≤∑Q∈F,if Q.time.scale=P.time.scale then A*e*‖a i x‖*packetWeight 4 P.time.len x Q.time.center else 0:=
          Finset.sum_le_sum H
        _=A*e*‖a i x‖*∑Q∈G,packetWeight 4 P.time.len x Q.time.center:=by
          rw [Finset.mul_sum,Finset.sum_filter]
        _≤_:=by
          have hh:=mul_le_mul_of_nonneg_left hrow (show 0≤A*e*‖a i x‖ by positivity)
          convert hh using 1 <;> ring
    have hm:=long_select_marginal hP ξ a q hi
    have hroot:ENNReal.ofReal ‖a i x‖≤ (longMarginal B J ξ a q x)^(1/q):=by
      have H:=ENNReal.rpow_le_rpow hm (one_div_nonneg.mpr hq.le)
      rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,←ENNReal.rpow_mul,
        show q*(1/q)=1 by field_simp [hq.ne'],ENNReal.rpow_one] at H
      exact H
    refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
    rw [ENNReal.ofReal_mul (by (have hw:=weightMass_nonneg 4; positivity))]
    exact mul_le_mul_left' hroot _
  · have hz:tileOutput F ξ a c x=0:=by
      unfold tileOutput
      apply Finset.sum_eq_zero
      intro P hP
      rw [tileJumpFactor_zero P (fun i h=>hsel ⟨P,hP,i,h⟩),mul_zero]
    change ENNReal.ofReal ‖tileOutput F ξ a c x‖≤_
    rw [hz,norm_zero,ENNReal.ofReal_zero]
    exact zero_le _

lemma localLacunary_L1 (A:ℝ)(hA:0<A)
    (hpacket:∀ρ:TreeClass,∀P:MultiTile ρ,∀x:ℝ,
      ‖tilePhysical P x‖≤A/(Real.sqrt P.time.len*(1+|x-P.time.center|/P.time.len)^12))
    {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{J:Dyadic}{M:ℤ}
    (hsep:separated S)(hB:B⊆fullTree S T)(hT:T.admissible M)
    (hlac:∀P∈B,modeContains .lacunary P T)(hJ:localGridCell B J)
    (hbounded:∀P∈S,P.bounded M)
    {N:ℕ}{E:Set ℝ}(hE:MeasurableSet E)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{q r μ e:ℝ}
    (hqr:q.HolderConjugate r)(hμ:0≤μ)(he:0≤e)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))
    (hm:∀x,StrictMono (fun i=>ξ i x))
    (hD:cutoffDensityBound S M E ξ a q (μ^q))
    (c:MultiTile ρ→ℂ)(hC:energyBound S M (fun P=>‖c P‖^2) e):
    (∫⁻x in E∩J.cell,ENNReal.ofReal ‖tileOutput (longTiles B J) ξ a c x‖)≤
      ENNReal.ofReal ((2:ℝ)^4*weightMass 4*A*4*9^4*e*μ*J.len):=by
  let K:ℝ:=2^4*weightMass 4*A*e
  have hK:0≤K:=by unfold K;(have hw:=weightMass_nonneg 4; positivity)
  have hD':=actual_long_lower_density .lacunary hB hT hlac hJ hbounded hE hqr.pos hμ hξ ha hD
  have hHolder:=marginal_root_holder hqr hμ B J E ξ a hξ ha hD'
  refine (lintegral_mono (fun x=>actual_lacunary_long_point A hA hpacket hsep hB hlac hbounded hqr.pos he c hC x (hm x))).trans ?_
  have hFm:Measurable (fun x=>longMarginal B J ξ a q x^(1/q)):=ENNReal.continuous_rpow_const.measurable.comp (longMarginal_measurable B J ξ a q hξ ha)
  rw [lintegral_const_mul _ hFm]
  refine (mul_le_mul_left' hHolder _).trans_eq ?_
  rw [←ENNReal.ofReal_mul hK]
  congr 1;unfold K;ring

end
end PlanarFourier.OST
