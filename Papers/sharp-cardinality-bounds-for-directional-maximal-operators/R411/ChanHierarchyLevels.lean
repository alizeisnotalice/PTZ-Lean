import R411.ChanBalanced
import Mathlib.Data.Nat.Log
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

def chanLevelSize (b J j:ℕ):ℝ := (b:ℝ)^(min j J)

lemma chanLevelIndex_exists {q:ℝ} {b:ℕ} (hq:1 ≤ q) (hb:2 ≤ b) :
    ∃ J:ℕ,(b:ℝ)^J ≤ q ∧ q < (b:ℝ)^(J+1) := by
  let n:=⌊q⌋₊
  have hn:0 < n:=Nat.floor_pos.mpr hq
  let J:=Nat.log b n
  have H1:b^J ≤ n:=Nat.pow_log_le_self b hn.ne'
  have H2:n < b^(J+1):=Nat.lt_pow_succ_log_self (by omega) n
  have hnq:(n:ℝ) ≤ q:=Nat.floor_le (by linarith)
  have hqN:q < (n:ℝ)+1:=Nat.lt_floor_add_one q
  have hH:b^J ≤ n:=H1
  have hr1:(b:ℝ)^J ≤ (n:ℝ):=by exact_mod_cast H1
  have hr2:(n:ℝ)+1 ≤ (b:ℝ)^(J+1):=by exact_mod_cast (Nat.succ_le_iff.mpr H2)
  exact ⟨J,hr1.trans hnq,hqN.trans_le hr2⟩

structure ChanSynchronousEdge {d F:ℕ} {Q H:Type} [Fintype Q] [Fintype H]
    {y:Q→DVec d} {q:ℝ} {b J:ℕ} (j:ℕ)
    (P:ChanBalancedPartition d F Q y q (chanLevelSize b J j))
    (ξ:H→DVec (d+1)) (p:ℕ) (A:ℝ) where
  next:ChanBalancedPartition d F Q y q (chanLevelSize b J (j+1))
  parent:next.P.I→P.P.I
  hPath:∀ a,parent (next.P.path a)=P.P.path a
  hBranch:∀ i,(Finset.univ.filter (fun j:next.P.I=>parent j=i)).card ≤ 2*b
  hRec:j < J→(chanMaxCross next.P ξ:ℝ) ≤ (p:ℝ)*(chanMaxCross P.P ξ:ℝ)+
      2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+4*(b:ℝ)*A*((b:ℝ)^j)^(α d)

theorem chanSyncEdge_exists {r F b m p:ℕ} {Q H:Type} [Fintype Q] [Fintype H] [Nonempty H]
    {y:Q→DVec (r+1)} {q:ℝ} {J:ℕ}
    (a:H→DVec (r+1)) (c:H→ℝ)
    (hd:2 ≤ r+1) (hb:2 ≤ b) (hm:r+1 ≤ m)
    (hGrowth:∀ N ≤ b,8*chanPatternCap (r+2) (r+2) N ≤ 2^m)
    (hKb:chanArrangementConstant (r+1) F ≤ (b:ℝ)/4)
    (hPenalty:Real.exp 2*(16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) F)) ≤ (p:ℝ)/(b:ℝ))
    (hCardQ:(Fintype.card Q:ℝ) ≤ q) (hJ:(b:ℝ)^J ≤ q)
    (hCapacity:∀ (P:ChanPartitionCells (r+1) F Q y) (cap:ℕ),0 < cap→ChanCapacityReceiver P b cap)
    (j:ℕ) (P:ChanBalancedPartition (r+1) F Q y q (chanLevelSize b J j)) :
    Nonempty (ChanSynchronousEdge j P (fun h=>actualChartFrequency (c h) (a h)) p
      (Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F)))) := by
  classical
  have hbR:0 < (b:ℝ):=by exact_mod_cast (show 0 < b by omega)
  have hb1:1 ≤ (b:ℝ):=by exact_mod_cast (show 1 ≤ b by omega)
  by_cases hj:j < J
  · have hT:chanLevelSize b J j=(b:ℝ)^j:=by simp [chanLevelSize,min_eq_left hj.le]
    have hT':chanLevelSize b J (j+1)=(b:ℝ)*chanLevelSize b J j := by
      unfold chanLevelSize
      rw [min_eq_left (by omega : j+1 ≤ J),min_eq_left hj.le,pow_succ']
    have ht:0 < chanLevelSize b J j:=by unfold chanLevelSize;positivity
    have hqt:(b:ℝ)*chanLevelSize b J j ≤ q := by
      rw [←hT']
      unfold chanLevelSize
      exact (pow_le_pow_right₀ hb1 (min_le_right _ _)).trans hJ
    have hcap:0 < ⌊2*q/((b:ℝ)*chanLevelSize b J j)⌋₊ := (chanBalance_capacity ht (by omega : 0 < b) hqt).1
    obtain ⟨S⟩:=chanBalancedAdvance_exists P a c hd (by omega : 0 < b) hm hGrowth hKb hPenalty ht hqt hCardQ
      (hCapacity P.P _ hcap)
    let P' : ChanBalancedPartition (r+1) F Q y q (chanLevelSize b J (j+1)) := {
      P:=S.next.P
      hSize:=by rw [hT'];exact S.next.hSize
      hCap:=by rw [hT'];exact S.next.hCap
    }
    refine ⟨{next:=P',parent:=S.parent,hPath:=S.hPath,hBranch:=S.hBranch,hRec:=?_}⟩
    intro H
    simpa only [hT] using S.hCross
  · have hT':chanLevelSize b J (j+1)=chanLevelSize b J j := by
      unfold chanLevelSize
      have Hj:J ≤ j:=Nat.le_of_not_gt hj
      rw [min_eq_right (by omega : J ≤ j+1),min_eq_right Hj]
    let P' : ChanBalancedPartition (r+1) F Q y q (chanLevelSize b J (j+1)) := {
      P:=P.P
      hSize:=by rw [hT'];exact P.hSize
      hCap:=by rw [hT'];exact P.hCap
    }
    refine ⟨{next:=P',parent:=id,hPath:=fun _=>rfl,hBranch:=?_,hRec:=fun H=>False.elim (hj H)}⟩
    intro i
    have H:(Finset.univ.filter (fun j:P.P.I=>id j=i))={i} := by ext j;simp
    rw [show (Finset.univ.filter (fun j:P'.P.I=>id j=i))=(Finset.univ.filter (fun j:P.P.I=>id j=i)) from rfl,H,Finset.card_singleton]
    omega

/-- Complete path-compatible system of actual balanced levels. The
levels beyond terminal J are stationary. -/
structure ChanHierarchyLevels (d F:ℕ) (Q H:Type) [Fintype Q] [Fintype H]
    (y:Q→DVec d) (ξ:H→DVec (d+1)) (q:ℝ) (b J p:ℕ) (A:ℝ) where
  level:∀ j,ChanBalancedPartition d F Q y q (chanLevelSize b J j)
  hRoot:Fintype.card (level 0).P.I=1
  parent:∀ j,(level (j+1)).P.I→(level j).P.I
  hPath:∀ j a,parent j ((level (j+1)).P.path a)=(level j).P.path a
  hBranch:∀ j i,(Finset.univ.filter (fun k:(level (j+1)).P.I=>parent j k=i)).card ≤ 2*b
  hRec:∀ j < J,(chanMaxCross (level (j+1)).P ξ:ℝ) ≤ (p:ℝ)*(chanMaxCross (level j).P ξ:ℝ)+
      2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+4*(b:ℝ)*A*((b:ℝ)^j)^(α d)

theorem chanHierarchyLevels_exists {r b m p:ℕ} {Q H:Type}
    [Fintype Q] [Fintype H] [Nonempty Q] [Nonempty H]
    (y:Q→DVec (r+1)) (a:H→DVec (r+1)) (c:H→ℝ)
    (hd:2 ≤ r+1) (hb:2 ≤ b) (hm:r+1 ≤ m)
    (hy:∀ a j,|y a j| ≤ 2)
    {q:ℝ} {J:ℕ} (hq:1 ≤ q)
    (hGrowth:∀ N ≤ b,8*chanPatternCap (r+2) (r+2) N ≤ 2^m)
    (hKb:chanArrangementConstant (r+1) ((r+1)+3) ≤ (b:ℝ)/4)
    (hPenalty:Real.exp 2*(16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) ((r+1)+3))) ≤ (p:ℝ)/(b:ℝ))
    (hCardQ:(Fintype.card Q:ℝ) ≤ q) (hJ:(b:ℝ)^J ≤ q)
    (hCapacity:∀ (P:ChanPartitionCells (r+1) ((r+1)+3) Q y) (cap:ℕ),0 < cap→ChanCapacityReceiver P b cap) :
    Nonempty (ChanHierarchyLevels (r+1) ((r+1)+3) Q H y (fun h=>actualChartFrequency (c h) (a h)) q b J p
      (Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) ((r+1)+3))))) := by
  let ξ(h:H):=actualChartFrequency (c h) (a h)
  let A:=Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) ((r+1)+3)))
  let root:=chanBalancedRoot (by omega : 0 < r+1) y hy hq hCardQ
  let root' : ChanBalancedPartition (r+1) ((r+1)+3) Q y q (chanLevelSize b J 0) := {
    P:=root.P
    hSize:=by simpa [chanLevelSize] using root.hSize
    hCap:=by simpa [chanLevelSize] using root.hCap
  }
  let step (j:ℕ) (P:ChanBalancedPartition (r+1) ((r+1)+3) Q y q (chanLevelSize b J j)) :
      ChanSynchronousEdge j P ξ p A :=
      Classical.choice (chanSyncEdge_exists a c hd hb hm hGrowth hKb hPenalty hCardQ hJ hCapacity j P)
  let L : ∀ j,ChanBalancedPartition (r+1) ((r+1)+3) Q y q (chanLevelSize b J j) :=
    Nat.rec root' (fun j P=>(step j P).next)
  let E (j:ℕ):ChanSynchronousEdge j (L j) ξ p A := step j (L j)
  have hRoot : Fintype.card (L 0).P.I=1 := by
    change Fintype.card Unit=1
    simp
  exact ⟨{
    level := L
    hRoot := hRoot
    parent := fun j=>(E j).parent
    hPath := fun j=>(E j).hPath
    hBranch := fun j=>(E j).hBranch
    hRec := fun j=>(E j).hRec
  }⟩

end
end R411
