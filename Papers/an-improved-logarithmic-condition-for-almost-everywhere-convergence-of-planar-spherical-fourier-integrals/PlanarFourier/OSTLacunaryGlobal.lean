import PlanarFourier.OSTLacunaryL1
import PlanarFourier.OSTLongGridBasic
namespace PlanarFourier.OST
open Set MeasureTheory Finset
open scoped Classical ENNReal BigOperators
open Function
noncomputable section
set_option maxHeartbeats 2700000

theorem actual_lacunary_long_tree_L1 (q r:ℝ)(hqr:q.HolderConjugate r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S B:Finset (MultiTile ρ),∀T:TreeTop,∀M:ℤ,
    separated S→B⊆fullTree S T→T.admissible M→
    (∀P∈B,modeContains .lacunary P T)→ (∀P∈S,P.bounded M)→
    ∀{N:ℕ}(E:Set ℝ),MeasurableSet E→∀ξ:Fin (N+1)→ℝ→ℝ,∀a:Fin N→ℝ→ℂ,
    (∀i,Measurable (ξ i))→ (∀i,Measurable (a i))→ (∀x,StrictMono (fun i=>ξ i x))→
    ∀μ e:ℝ,0≤μ→0≤e→cutoffDensityBound S M E ξ a q (μ^q)→
    ∀c:MultiTile ρ→ℂ,energyBound S M (fun P=>‖c P‖^2) e→
    (∑'J:{J:Dyadic//localGridCell B J},
      ∫⁻x in E∩J.1.cell,ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖)≤
      ENNReal.ofReal (C*e*μ*T.len):=by
  obtain ⟨A,hA,H⟩:=uniform_modelPacket_decay 12
  let K:ℝ:=16*(1+weightMass 4)*A*4*9^4
  have hK:0<K:=by unfold K;(have hw:=weightMass_nonneg 4; positivity)
  refine ⟨11*K,by positivity,?_⟩
  intro ρ S B T M hsep hB hT hlac hbounded N E hE ξ a hξ ha hm μ e hμ he hD c hC
  let F:=fun J:{J:Dyadic//localGridCell B J}=>
    ∫⁻x in E∩J.1.cell,ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖
  have hz:∀J,¬ (longTiles B J.1).Nonempty→F J=0:=by
    intro J h
    simp [F,Finset.not_nonempty_iff_eq_empty.mp h,tileOutput]
  rw [show (∑'J:{J:Dyadic//localGridCell B J},∫⁻x in E∩J.1.cell,
    ENNReal.ofReal ‖tileOutput (longTiles B J.1) ξ a c x‖)=∑'J,F J from rfl,
    longGrid_sum_restrict F hz]
  have hlocal:∀J:ActiveLongGrid B,F J.1≤ENNReal.ofReal (K*e*μ)*ENNReal.ofReal J.1.1.len:=by
    intro J
    rw [←ENNReal.ofReal_mul (by positivity)]
    refine (localLacunary_L1 A hA H hsep hB hT hlac J.1.2 hbounded hE hqr hμ he hξ ha hm hD c hC).trans ?_
    apply ENNReal.ofReal_le_ofReal
    unfold K
    nlinarith [mul_nonneg hA.le (show 0≤e*μ*J.1.1.len by have := J.1.1.len_pos; positivity)]
  refine (ENNReal.tsum_le_tsum hlocal).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_left' (activeLongGrid_mass (fun P hP=>(mem_fullTree.mp (hB hP)).2)) _).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1;ring

end
end PlanarFourier.OST
