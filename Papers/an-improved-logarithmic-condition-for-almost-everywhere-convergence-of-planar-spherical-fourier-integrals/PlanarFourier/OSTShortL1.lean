import PlanarFourier.OSTLocalGridMass
namespace PlanarFourier.OST
open MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def tileOutput {ρ:TreeClass}{N:ℕ}(B:Finset (MultiTile ρ))
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)(x:ℝ):ℂ:=
  ∑P∈B,c P*tilePhysical P x*tileJumpFactor P ξ a x

lemma tileOutput_measurable {ρ:TreeClass}{N:ℕ}(B:Finset (MultiTile ρ))
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i)):
    Measurable (tileOutput B ξ a c):=by
  unfold tileOutput
  exact Finset.measurable_sum _ (fun P _=>((measurable_const.mul (tileSchwartz P).continuous.measurable).mul
    (tileJumpFactor_measurable P hξ ha)))

lemma localShort_L1 {ρ:TreeClass}{S B:Finset (MultiTile ρ)}{T:TreeTop}{M:ℤ}{J:Dyadic}
    (hsep:separated S)(hB:B⊆fullTree S T)(hJ:localGridCell B J)
    (hbounded:∀P∈S,P.bounded M)
    {N:ℕ}{E:Set ℝ}(hE:MeasurableSet E)
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}{q r μ e:ℝ}
    (hqr:q.HolderConjugate r)(hμ:0≤μ)(he:0≤e)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))
    (hm:∀x,StrictMono (fun i=>ξ i x))
    (hD:cutoffDensityBound S M E ξ a q (μ^q))
    (c:MultiTile ρ→ℂ)(hC:energyBound S M (fun P=>‖c P‖^2) e)
    {A:ℝ}(hA:0<A)
    (hpacket:∀ρ:TreeClass,∀P:MultiTile ρ,∀x:ℝ,
      ‖tilePhysical P x‖≤A/(Real.sqrt P.time.len*(1+|x-P.time.center|/P.time.len)^12)):
    (∫⁻x in E∩J.cell,ENNReal.ofReal ‖tileOutput (shortTiles B J) ξ a c x‖)≤
      ENNReal.ofReal ((2:ℝ)^46*A*(1+weightMass 4)*e*μ*shortGeometryBudget T J):=by
  have hBS:B⊆S:=fun P hP=>(mem_fullTree.mp (hB hP)).1
  have hD':=cutoffDensityBound_subset hBS hD
  have hC':=energyBound_subset hBS (fun _=>by positivity) hC
  let F:=shortTiles B J
  let K:ℝ:=(2:ℝ)^16*A*e*μ
  have hK:0≤K:=by unfold K;positivity
  have hpt:∀x,ENNReal.ofReal ‖tileOutput F ξ a c x‖≤
    ∑P∈F,ENNReal.ofReal ‖c P*tilePhysical P x*tileJumpFactor P ξ a x‖:=by
    intro x
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
  refine ((lintegral_mono hpt).trans_eq (lintegral_finset_sum _ (fun P _=>ENNReal.measurable_ofReal.comp
    (((measurable_const.mul (tileSchwartz P).continuous.measurable).mul
      (tileJumpFactor_measurable P hξ ha)).norm)))).trans ?_
  have hI:∀P∈F,(∫⁻x in E∩J.cell,ENNReal.ofReal ‖c P*tilePhysical P x*tileJumpFactor P ξ a x‖)≤
      ENNReal.ofReal (K*(2048*J.len*(P.time.len/J.len)^2*packetWeight 4 P.time.len J.center P.time.center)):=by
    intro P hP
    have hp:P∈B:=(mem_filter.mp hP).1
    have H:=actual_local_tile_L1 A hA hpacket hJ hp (hbounded P (hBS hp)) hE hqr hμ he hξ ha hm hD' c hC'
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    have H':=tileShort_scalar hJ hp (mem_filter.mp hP).2 hqr
    have H'':=mul_le_mul_of_nonneg_left H' hK
    unfold K at *
    nlinarith only [H'']
  refine (Finset.sum_le_sum hI).trans ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun P _=>mul_nonneg hK (by (have hw:=packetWeight_nonneg 4 P.time.len_pos J.center P.time.center; have hj:=J.len_pos; positivity)))]
  apply ENNReal.ofReal_le_ofReal
  have hsum:=shortTile_row_total hsep hB hJ
  have hEq:∑P∈F,K*(2048*J.len*(P.time.len/J.len)^2*packetWeight 4 P.time.len J.center P.time.center)=
      K*2048*J.len*∑P∈F,(P.time.len/J.len)^2*packetWeight 4 P.time.len J.center P.time.center:=by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun P hP=>?_);ring
  rw [hEq]
  have H:=mul_le_mul_of_nonneg_left hsum (show 0≤K*2048*J.len by have hJlen:=J.len_pos; positivity)
  refine H.trans ?_
  unfold K shortGeometryBudget
  have hMass:=weightMass_nonneg 4
  have hb:0≤A*e*μ*J.len*(min 1 (T.len/J.len))^2:=by have hJlen:=J.len_pos; positivity
  have hh:(2:ℝ)^46*(1+weightMass 4)-(2:ℝ)^16*2048*2^18*(4/3)*weightMass 4≥0:=by
    norm_num at *;linarith
  nlinarith only [mul_nonneg hh hb]

/-- The genuine short-tile part in the countable maximal spatial
partition has total L¹ at most C e μ |I_T|.  This part uses no
variational Fourier theorem. -/
theorem actual_short_tree_L1 {q r:ℝ}(hqr:q.HolderConjugate r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S B:Finset (MultiTile ρ),∀T:TreeTop,∀M:ℤ,
    separated S→B⊆fullTree S T→ (∀P∈S,P.bounded M)→
    ∀{N:ℕ}(E:Set ℝ),MeasurableSet E→∀ξ:Fin (N+1)→ℝ→ℝ,∀a:Fin N→ℝ→ℂ,
    (∀i,Measurable (ξ i))→ (∀i,Measurable (a i))→ (∀x,StrictMono (fun i=>ξ i x))→
    ∀μ e:ℝ,0≤μ→0≤e→cutoffDensityBound S M E ξ a q (μ^q)→
    ∀c:MultiTile ρ→ℂ,energyBound S M (fun P=>‖c P‖^2) e→
    (∑'J:{J:Dyadic//localGridCell B J},
      ∫⁻x in E∩J.1.cell,ENNReal.ofReal ‖tileOutput (shortTiles B J.1) ξ a c x‖)≤
      ENNReal.ofReal (C*e*μ*T.len):=by
  obtain ⟨A,hA,H⟩:=uniform_modelPacket_decay 12
  let K:ℝ:=2^46*A*(1+weightMass 4)
  have hK:0<K:=by unfold K;(have hw:=weightMass_nonneg 4; positivity)
  refine ⟨33*K,by positivity,?_⟩
  intro ρ S B T M hsep hB hbounded N E hE ξ a hξ ha hm μ e hμ he hD c hC
  let G:={J:Dyadic//localGridCell B J}
  have hm0:0≤K*e*μ:=by positivity
  have hlocal:∀J:G,(∫⁻x in E∩J.1.cell,ENNReal.ofReal ‖tileOutput (shortTiles B J.1) ξ a c x‖)≤
    ENNReal.ofReal (K*e*μ)*ENNReal.ofReal (shortGeometryBudget T J.1):=by
    intro J
    rw [←ENNReal.ofReal_mul hm0]
    exact localShort_L1 hsep hB J.2 hbounded hE hqr hμ he hξ ha hm hD c hC hA H
  refine (ENNReal.tsum_le_tsum hlocal).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_left' (localGrid_geometry_tsum (fun P hP=>(mem_fullTree.mp (hB hP)).2)) _).trans_eq ?_
  rw [←ENNReal.ofReal_mul hm0];congr 1;ring

end
end PlanarFourier.OST
