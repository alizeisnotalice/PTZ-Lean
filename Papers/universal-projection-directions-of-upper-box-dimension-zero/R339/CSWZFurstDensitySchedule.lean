import R339.CSWZFurstDensityGain
import R339.CSWZBranchSchedule
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

lemma uniformZoomLevel_parent {d B n a l:ℕ}(h:a+l ≤ n)(U:Finset (Param d))(q:Param d):
    uniformZoomLevel B a l (cubeParent B n U) q=uniformZoomLevel B a l U q:=by
  unfold uniformZoomLevel descendants
  rw [cubeParent_nested h]

/-- All adjacent local bounds combine along an arbitrary finite
block schedule, using actual reference cells and density gain. The
same reference tree is used throughout recursive coarse splits. -/
theorem actual_denseGain_schedule {B k m Jbase:ℕ}(hB:0 < B)
    (ls:List ℕ)(hj:ls.sum ≤ Jbase)(U:Finset (Param (k+m)))
    (hUg:GridPoints (baseScale B ls.sum) U)(hU:CubeUniform B ls.sum U)
    (hBox:∀p∈U,p∈unitCube (k+m))(γ C Cmax:ℝ)(g:ℕ×ℕ→ℝ)(hC:1 ≤ C):
    let N:=(B*Jbase+2)*(k+m+k*m)
    let K:=regularStepLoss (k+m) N 0
    let Loss:=Real.log (furstProductLoss k m N)/macroLog B
    K^ls.length*C ≤ Cmax→
    (∀p∈macroSchedule ls,∀q∈cubeParent B p.1 U,
      DenseFurstGain B k m (p.2-p.1) (uniformZoomLevel B p.1 (p.2-p.1) U q) γ Cmax (g p))→
    DenseFurstGain B k m ls.sum U γ C (((macroSchedule ls).map g).sum-(ls.length:ℝ)*Loss):=by
  let N:=(B*Jbase+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N 0
  let Loss:=Real.log (furstProductLoss k m N)/macroLog B
  dsimp only
  intro hReserve hLocal
  induction ls generalizing U C with
  |nil=>
    simpa [macroSchedule] using denseGain_trivial B k m 0 U γ C
  |cons l ls ih=>
    let n:=ls.sum
    let j:=(l::ls).sum
    have hEq:j=n+l:=by unfold j n;simp;omega
    have hn:n ≤ j:=by omega
    let Uc:=cubeParent B n U
    have hUcg:GridPoints (baseScale B n) Uc:=cubeParent_grid B n U
    have hUc:CubeUniform B n Uc:=(cubeUniform_levels hUg hU).1 n hn
    have hBoxc:∀p∈Uc,p∈unitCube (k+m):=by
      intro p hp
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
      exact snap_unit (baseScale_pos B n) (hBox x hx)
    have hK:1 ≤ K:=(regularStepLoss_bounds (k+m) N 0).1
    let C1:=K*C
    have hC1:1 ≤ C1:=one_le_mul_of_one_le_of_one_le hK hC
    have hReserve1:K^ls.length*C1 ≤ Cmax:=by
      calc
        _=K^(l::ls).length*C:=by unfold C1;simp only [List.length_cons,pow_succ];ring
        _ ≤ _:=hReserve
    have hRC:C1 ≤ Cmax:=by
      have H:1 ≤ K^ls.length:=one_le_pow₀ hK
      have H1:C1≤K^ls.length*C1:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right H (show 0≤C1 by linarith only [hC1])
      exact H1.trans hReserve1
    have hLocalc:∀p∈macroSchedule ls,∀q∈cubeParent B p.1 Uc,
      DenseFurstGain B k m (p.2-p.1) (uniformZoomLevel B p.1 (p.2-p.1) Uc q) γ Cmax (g p):=by
      intro p hp q hq
      obtain ⟨hp1,hp2⟩:=macroSchedule_bounds hp
      have hqa:q∈cubeParent B p.1 U:=by
        unfold Uc at hq
        rwa [cubeParent_nested (hp1.trans hp2)] at hq
      have H:=hLocal p (List.mem_cons_of_mem _ hp) q hqa
      unfold Uc
      rw [uniformZoomLevel_parent (show p.1+(p.2-p.1) ≤ n by omega)]
      exact H
    have HC:=ih (show ls.sum ≤ Jbase from hn.trans hj) Uc hUcg hUc hBoxc C1 hC1 hReserve1 hLocalc
    have HF:∀q∈cubeParent B n U,DenseFurstGain B k m (j-n) (uniformZoomLevel B n (j-n) U q) γ (K*C) (g (n,n+l)):=by
      intro q hq
      have H:=hLocal (n,n+l) (by simp only [macroSchedule,List.mem_cons];left;rfl) q hq
      have hLen:j-n=n+l-n:=by rw [hEq]
      simpa only [hLen] using denseGain_mono_constant hRC H
    have H:=actual_denseGain_split (Jbase:=Jbase) hB hn hj U hUg hU hBox γ C
      (((macroSchedule ls).map g).sum-(ls.length:ℝ)*Loss) (g (n,n+l)) hC HC HF
    have hExp:((macroSchedule (l::ls)).map g).sum-((l::ls).length:ℝ)*Loss=
        ((macroSchedule ls).map g).sum-(ls.length:ℝ)*Loss+g (n,n+l)-Loss:=by
      simp only [macroSchedule,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      unfold n
      ring
    rw [hExp]
    exact H

end
end R339.CSWZ
