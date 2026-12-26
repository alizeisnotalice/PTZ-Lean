import R339.CSWZFurstDensitySchedule
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual disjoint interval schedule with arbitrary gaps omitted.
The root gain sums only the selected real integer-endpoint intervals;
every gap is a genuine trivial normalized affine-cell estimate. -/
theorem actual_denseGain_interval_family {B k m j Jmax:ℕ}(hB:0 < B)
    (U:Finset (Param (k+m)))(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hBox:∀p∈U,p∈unitCube (k+m))(γ C Cmax:ℝ)(hC:1 ≤ C)
    (L:Finset (ℝ×ℝ))(g:ℝ×ℝ→ℝ)
    (hRep:∀p∈L,∃a b:ℕ,a < b∧b ≤ j∧p=((a:ℝ),(b:ℝ)))
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hCount:2*L.card+1 ≤ Jmax):
    let N:=(B*j+2)*(k+m+k*m)
    let K:=regularStepLoss (k+m) N 0
    let Loss:=Real.log (furstProductLoss k m N)/macroLog B
    K^Jmax*C ≤ Cmax→
    (∀a b:ℕ,realBranchCell (a,b)∈L→∀q∈cubeParent B a U,
      DenseFurstGain B k m (b-a) (uniformZoomLevel B a (b-a) U q) γ Cmax (g (realBranchCell (a,b))))→
    DenseFurstGain B k m j U γ C ((∑p∈L,g p)-(Jmax:ℝ)*Loss):=by
  let N:=(B*j+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N 0
  let Loss:=Real.log (furstProductLoss k m N)/macroLog B
  dsimp only
  intro hReserve hLocal
  obtain ⟨ls,hls,hLen,hPos,hMem,hInv⟩:=actual_real_interval_schedule L j hRep hD
  let G:=fun p:ℕ×ℕ=>if realBranchCell p∈L then g (realBranchCell p) else 0
  have hK:1 ≤ K:=(regularStepLoss_bounds (k+m) N 0).1
  have hRes:K^ls.length*C ≤ Cmax:=(mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hK (hLen.trans hCount)) (by linarith)).trans hReserve
  have hLoc:∀p∈macroSchedule ls,∀q∈cubeParent B p.1 U,
    DenseFurstGain B k m (p.2-p.1) (uniformZoomLevel B p.1 (p.2-p.1) U q) γ Cmax (G p):=by
    intro p hp q hq
    by_cases h:realBranchCell p ∈ L
    · have H:=hLocal p.1 p.2 h q hq
      simpa only [G,if_pos h] using H
    · simpa only [G,if_neg h] using denseGain_trivial B k m (p.2-p.1) (uniformZoomLevel B p.1 (p.2-p.1) U q) γ Cmax
  have hJ:ls.sum ≤ j:=hls.le
  have hUg':GridPoints (baseScale B ls.sum) U:=by rwa [hls]
  have hU':CubeUniform B ls.sum U:=by rwa [hls]
  have H:=actual_denseGain_schedule (Jbase:=j) hB ls hJ U hUg' hU' hBox γ C Cmax G hC hRes hLoc
  have hSum:((macroSchedule ls).map G).sum=∑p∈L,g p:=actual_real_interval_schedule_sum L ls hPos hMem hInv g
  have hLoss:0 ≤ Loss:=by
    unfold Loss
    have hPos:0<furstProductLoss k m N:=by unfold furstProductLoss furstLoss;positivity
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hPos))) (macroLog_pos hB).le
  have hE:(∑p∈L,g p)-(Jmax:ℝ)*Loss ≤ ((macroSchedule ls).map G).sum-(ls.length:ℝ)*Loss:=by
    rw [hSum]
    have H0:(ls.length:ℝ) ≤ Jmax:=by exact_mod_cast hLen.trans hCount
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right H0 hLoss) _
  rw [hls] at H
  exact denseGain_mono_exponent hB hE H

end
end R339.CSWZ
