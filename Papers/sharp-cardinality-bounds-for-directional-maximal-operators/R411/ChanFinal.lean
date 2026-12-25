import R411.ChanHierarchyBudget
import R411.CapacityReceiver
import R411.ChanTestTransfer
import R411.ChanRawAdapter
import R411.ChanRawSmall
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

/-- Chan's actual geometric partition hierarchy, with all finite
hyperplane counting, capacity refinement and global crossing
coordination proved. Uniform in every labelled general-position chart
configuration and every real cardinality bound q≥1. -/
theorem actualChanRawHierarchy_proved (d:ℕ) (hd:2 ≤ d) :
    ActualChanRawHierarchy d := by
  cases d with
  | zero => omega
  | succ r =>
    let d:=r+1
    let F:=d+3
    let K:=chanArrangementConstant d F
    have hK:0 < K := by dsimp[K,chanArrangementConstant];positivity
    obtain ⟨b,m,p,hb,hm,hKb,hGrowth,hPenalty,hp⟩:=
      chanRefinement_parameters (d:=d) hd (d+1) hK (by norm_num : 0 < (2:ℝ))
    let A:=Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff d b K)
    have hA:0 ≤ A:=by dsimp[A,K,chanVertexCoeff,chanArrangementConstant];positivity
    let K0:=chanHierarchyConst d b A
    have hK0:0 < K0:=by dsimp[K0,chanHierarchyConst];positivity
    let B:=max d (2*b)
    let Ccross:ℝ:=chanRawConst d K0
    have hCcross:0 < Ccross:=by dsimp[Ccross,chanRawConst];positivity
    refine ⟨b,2*b,B,F,Ccross,by omega,by omega,by dsimp[F];omega,hCcross,?_⟩
    intro Q instQ q hq hcard y hy hgen
    by_cases hSmall:Fintype.card Q ≤ d
    · exact chanRaw_small hd (by omega : 2 ≤ b) hq hCcross.le hSmall
    · have hbig:d+1 ≤ Fintype.card Q:=by omega
      letI:Nonempty Q:=Fintype.card_pos_iff.mp (by omega)
      let H:=Fin d ↪ Q
      letI : Nonempty H := Function.Embedding.nonempty_of_card_le (by simpa [H] using (show d ≤ Fintype.card Q by omega))
      let ξ:H→DVec (d+1):=geometryTestFamily y hgen
      let a(h:H):DVec d:=chanTestTail (ξ h)
      let c(h:H):ℝ:=ξ h 0
      have hFreq:∀ h,actualChartFrequency (c h) (a h)=ξ h:=fun h=>chanTestFreq_tail (ξ h)
      have hyinj:Function.Injective y:=geometryGeneralPosition_injective (by omega : 0 < d) y hgen
      obtain ⟨J,hJ,hJ'⟩:=chanLevelIndex_exists hq (by omega : 2 ≤ b)
      have hCapacity (P:ChanPartitionCells d F Q y) (cap:ℕ) (hcap:0 < cap) : ChanCapacityReceiver P b cap :=
        chanCapacityReceiver_actual (by omega : 0 < d) (by dsimp[F];omega) hcap hyinj P
      obtain ⟨L⟩:=chanHierarchyLevels_exists (r:=r) y a c hd (by omega : 2 ≤ b) hm hy hq hGrowth hKb hPenalty hcard hJ hCapacity
      have hFreqFun : (fun h=>actualChartFrequency (c h) (a h))=geometryTestFamily y hgen := funext hFreq
      rw [hFreqFun] at L
      let f (j:ℕ):ℝ := chanMaxCross (L.level j).P (geometryTestFamily y hgen)
      have hL0:f 0 ≤ 1 := by
        have H1:=chanMaxCross_le_card (L.level 0).P (geometryTestFamily y hgen)
        rw [L.hRoot] at H1
        change (chanMaxCross (L.level 0).P (geometryTestFamily y hgen):ℝ) ≤ 1
        exact_mod_cast H1
      have hLM:Real.log (Fintype.card H:ℝ) ≤ (d:ℝ)*Real.log (2+q):=
        chanTest_log_bound hq hcard
      have hLR (j:ℕ) (hj:j < J) : f (j+1) ≤ (p:ℝ)*f j+2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+
          4*(b:ℝ)*A*((b:ℝ)^j)^(α d) := L.hRec j hj
      have hBound := chanCross_recurrence_bound (d:=d) hd (by omega : 2 ≤ b) hA hq hLM hp f hL0 hLR
      exact chanRaw_of_levels hd (by omega : 2 ≤ b) hq hK0.le hJ hJ' hgen L hBound

/-- All three actual paper theorems, without any assumed Chan hierarchy
or other geometric/analytic target receiver. -/
theorem paper_R411_main_unconditional : PaperR411MainTheorems :=
  paper_R411_main_from_raw_Chan_hierarchy actualChanRawHierarchy_proved

#print axioms actualChanRawHierarchy_proved
#print axioms paper_R411_main_unconditional
end
end R411
