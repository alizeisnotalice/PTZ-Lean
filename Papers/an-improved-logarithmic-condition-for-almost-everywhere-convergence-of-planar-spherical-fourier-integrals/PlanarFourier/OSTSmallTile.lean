import PlanarFourier.OSTTreeTileLocal
namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
open Filter
noncomputable section
set_option maxHeartbeats 2200000

lemma localCoeff_abs {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{c:MultiTile ρ→ℂ}{e:ℝ}
    (he:0≤e)(hE:energyBound S M (fun P=>‖c P‖^2) e)
    {P:MultiTile ρ}(hP:P∈S)(hB:P.bounded M):‖c P‖≤e*Real.sqrt P.time.len:=by
  have H:=singleton_coeff_sq hE (fun _=>by positivity) hP hB
  have H':(e*Real.sqrt P.time.len)^2=e^2*P.time.len:=by
    rw [mul_pow,Real.sq_sqrt P.time.len_pos.le]
  rw [←H'] at H
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (Real.sqrt_nonneg _))).mp H

/-- Each individual tile, without any lacunary or short-scale
assumption yet, has a spatially weighted actual local L¹ budget. -/
lemma actual_local_tile_L1 (A:ℝ)(hA:0<A)
    (hpacket:∀ρ:TreeClass,∀P:MultiTile ρ,∀x:ℝ,
      ‖tilePhysical P x‖≤A/(Real.sqrt P.time.len*(1+|x-P.time.center|/P.time.len)^12))
    {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{J:Dyadic}
    (hJ:localGridCell S J){P:MultiTile ρ}(hP:P∈S)(hB:P.bounded M)
    {N:ℕ}{E:Set ℝ}(hE:MeasurableSet E)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{q r μ e:ℝ}
    (hqr:q.HolderConjugate r)(hμ:0≤μ)(he:0≤e)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))
    (hm:∀x,StrictMono (fun i=>ξ i x))
    (hD:cutoffDensityBound S M E ξ a q (μ^q))
    (c:MultiTile ρ→ℂ)(hC:energyBound S M (fun P=>‖c P‖^2) e):
    (∫⁻x in E∩J.cell,ENNReal.ofReal ‖c P*tilePhysical P x*tileJumpFactor P ξ a x‖)≤
      ENNReal.ofReal ((2:ℝ)^16*A*e*μ*P.time.len^(1/q)*J.len^(1/r)*
        packetWeight 8 P.time.len J.center P.time.center):=by
  let D:=centerBase P.time J
  let L:=P.time.len
  have hD0:0<D:=centerBase_pos ..
  have hL:0<L:=P.time.len_pos
  have hS:=Real.sqrt_pos.2 hL
  have hc:=localCoeff_abs he hC hP hB
  have hpow:=tileLocal_densityPower hJ hP hB hE hqr.pos hμ hξ ha hm hD
  have hhold:=tileLocal_holder hqr hμ J P E ξ a hξ ha hpow
  let K:=2^12*A*e/(D^12)
  have hK:0≤K:=by unfold K; positivity
  have hpt:∀x∈E∩J.cell,ENNReal.ofReal ‖c P*tilePhysical P x*tileJumpFactor P ξ a x‖≤
      ENNReal.ofReal K*ENNReal.ofReal ‖tileJumpFactor P ξ a x‖:=by
    intro x hx
    have hxD:= (localGrid_centerCompare hJ hP hx.2).1
    change D≤2*(1+|x-P.time.center|/L) at hxD
    have hd12:D^12≤(2:ℝ)^12*(1+|x-P.time.center|/L)^12:=by
      rw [←mul_pow]
      exact pow_le_pow_left₀ hD0.le hxD 12
    have hBound:‖c P‖*‖tilePhysical P x‖≤K:=by
      have H0:=mul_le_mul hc (hpacket ρ P x) (norm_nonneg _) (mul_nonneg he hS.le)
      refine H0.trans ?_
      unfold K
      change e*Real.sqrt L*(A/(Real.sqrt L*(1+|x-P.time.center|/L)^12))≤_
      rw [show e*Real.sqrt L*(A/(Real.sqrt L*(1+|x-P.time.center|/L)^12))=
        e*A/(1+|x-P.time.center|/L)^12 from by field_simp [hS.ne',show 1+|x-P.time.center|/L≠0 by positivity];ring]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_nonneg (mul_nonneg he hA.le) (sub_nonneg.mpr hd12)]
    rw [norm_mul,norm_mul,←ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))
  calc
    _≤∫⁻x in E∩J.cell,ENNReal.ofReal K*ENNReal.ofReal ‖tileJumpFactor P ξ a x‖:=
      lintegral_mono_ae ((ae_restrict_iff' (hE.inter J.cell_measurable)).mpr (Eventually.of_forall hpt))
    _=ENNReal.ofReal K*(∫⁻x in E∩J.cell,ENNReal.ofReal ‖tileJumpFactor P ξ a x‖):=
      lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (tileJumpFactor_measurable P hξ ha).norm)
    _≤ENNReal.ofReal K*ENNReal.ofReal ((2*D)^4*μ*L^(1/q)*J.len^(1/r)):=
      mul_le_mul_left' hhold _
    _=_:=by
      rw [←ENNReal.ofReal_mul hK]
      congr 1
      unfold K packetWeight
      rw [abs_sub_comm P.time.center J.center]
      change 2^12*A*e/D^12*((2*D)^4*μ*P.time.len^(1/q)*J.len^(1/r))=
        2^16*A*e*μ*P.time.len^(1/q)*J.len^(1/r)*(D^8)⁻¹
      field_simp [hD0.ne'];ring

lemma smallTile_weight_split {ρ:TreeClass}{S:Finset (MultiTile ρ)}{J:Dyadic}
    (hJ:localGridCell S J){P:MultiTile ρ}(hP:P∈S)(hL:P.time.len≤J.len):
    packetWeight 8 P.time.len J.center P.time.center≤
      (2*P.time.len/J.len)^4*packetWeight 4 P.time.len J.center P.time.center:=by
  have hcen:J.center∈J.cell:=by
    change J.lo≤J.center∧J.center<J.hi
    rw [J.hi_eq_lo_add];unfold Dyadic.center
    constructor<;>linarith [J.len_pos]
  have H:=localGrid_small_distance hJ hP hL hcen
  rw [abs_sub_comm] at H
  let D:=1+|P.time.center-J.center|/P.time.len
  have hD:0<D:=add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) P.time.len_pos.le)
  have hR:0<2*P.time.len/J.len:=div_pos (mul_pos (by norm_num) P.time.len_pos) J.len_pos
  have B:J.len≤(2*P.time.len)*D:=by
    unfold D
    rw [mul_add,mul_one,show 2*P.time.len*(|P.time.center-J.center|/P.time.len)=2*|P.time.center-J.center| by field_simp [P.time.len_ne_zero];ring]
    linarith [P.time.len_pos,H]
  have hb:D⁻¹≤2*P.time.len/J.len:=by
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ hD J.len_pos).mpr (by simpa using B)
  unfold packetWeight
  change (D^8)⁻¹≤(2*P.time.len/J.len)^4*(D^4)⁻¹
  rw [show (D^8)⁻¹=(D⁻¹)^4*(D^4)⁻¹ from by field_simp [hD.ne'];ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) hb 4

end
end PlanarFourier.OST
