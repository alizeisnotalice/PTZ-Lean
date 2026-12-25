import R411.ChanRootPartition
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

structure ChanBalancedPartition (d F:ℕ) (Q:Type) [Fintype Q] (y:Q→DVec d) (q t:ℝ) where
  P:ChanPartitionCells d F Q y
  hSize:(Fintype.card P.I:ℝ) ≤ t
  hCap:∀ i:P.I,(Fintype.card (P.fiber i):ℝ) ≤ 2*q/t

/-- Cap arithmetic for actual finite refinement at all t' ≤ q. -/
lemma chanBalance_capacity {q t:ℝ} {b:ℕ} (ht:0 < t) (hb:0 < b) (hq:(b:ℝ)*t ≤ q) :
    let cap:=⌊2*q/((b:ℝ)*t)⌋₊
    0 < cap ∧ (cap:ℝ) ≤ 2*q/((b:ℝ)*t) ∧
      q/(cap:ℝ) ≤ 3*((b:ℝ)*t)/4 ∧
      (2*q/t)/(cap:ℝ) ≤ 3*(b:ℝ)/2 := by
  let T:ℝ:=(b:ℝ)*t
  let cap:=⌊2*q/T⌋₊
  have hT:0 < T:=by dsimp[T];positivity
  have hQ:0 < q:=hT.trans_le hq
  have hC0 : (4/3:ℝ)*(q/T) ≤ (cap:ℝ) := chanCapacity_floor hT hq
  have hC:0 < (cap:ℝ):=(by positivity : 0 < (4/3:ℝ)*(q/T)).trans_le hC0
  have hCap:0 < cap:=by exact_mod_cast hC
  refine ⟨hCap,Nat.floor_le (by positivity),?_,?_⟩
  · apply (div_le_iff₀ hC).mpr
    have H:=mul_le_mul_of_nonneg_left hC0 (show 0 ≤ 3*T/4 by positivity)
    have hE:3*T/4*((4/3:ℝ)*(q/T))=q:=by field_simp;ring
    rw [hE] at H
    exact H
  · apply (div_le_iff₀ hC).mpr
    have H:=mul_le_mul_of_nonneg_left hC0 (show 0 ≤ 3*(b:ℝ)/2 by positivity)
    have hE:3*(b:ℝ)/2*((4/3:ℝ)*(q/T))=2*q/t:=by
      dsimp[T];field_simp;ring
    rwa [hE] at H

def chanBalancedRoot {d:ℕ} (hd:0 < d) {Q:Type} [Fintype Q] [Nonempty Q]
    (y:Q→DVec d) (hy:∀ a j,|y a j| ≤ 2) {q:ℝ} (hq:1 ≤ q)
    (hcard:(Fintype.card Q:ℝ) ≤ q) : ChanBalancedPartition d (d+3) Q y q 1 where
  P:=chanRootPartition hd y hy
  hSize:=by change (Fintype.card Unit:ℝ) ≤ 1;simp
  hCap:=by
    intro i
    have H:Fintype.card ((chanRootPartition hd y hy).fiber i) ≤ Fintype.card Q :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hH: (Fintype.card ((chanRootPartition hd y hy).fiber i):ℝ) ≤ q := (Nat.cast_le.mpr H).trans hcard
    linarith

/-- Actual balanced step data. Parent relation is retained explicitly, so
the final path theorem is not a reconstruction from independently
chosen synchronous partitions. -/
structure ChanAdvance {d F:ℕ} {Q H:Type} [Fintype Q] [Fintype H] {y:Q→DVec d}
    {q t:ℝ} (P:ChanBalancedPartition d F Q y q t) (t':ℝ) (ξ:H→DVec (d+1)) (b:ℕ) (B:ℝ) where
  next:ChanBalancedPartition d F Q y q t'
  parent:next.P.I→P.P.I
  hPath:∀ a,parent (next.P.path a)=P.P.path a
  hBranch:∀ i,(Finset.univ.filter (fun j:next.P.I=>parent j=i)).card ≤ 2*b
  hCross:(chanMaxCross next.P ξ:ℝ) ≤ B

theorem chanBalancedAdvance_exists {r F b m p:ℕ} {Q H:Type}
    [Fintype Q] [Fintype H] [Nonempty H] {y:Q→DVec (r+1)}
    {q t:ℝ} (P:ChanBalancedPartition (r+1) F Q y q t)
    (a:H→DVec (r+1)) (c:H→ℝ)
    (hd:2 ≤ r+1) (hb:0 < b) (hm:r+1 ≤ m)
    (hGrowth:∀ N ≤ b,8*chanPatternCap (r+2) (r+2) N ≤ 2^m)
    (hKb:chanArrangementConstant (r+1) F ≤ (b:ℝ)/4)
    (hPenalty:Real.exp 2*(16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) F)) ≤ (p:ℝ)/(b:ℝ))
    (ht:0 < t) (hqt:(b:ℝ)*t ≤ q) (hCardQ:(Fintype.card Q:ℝ) ≤ q)
    (hCap:ChanCapacityReceiver P.P b ⌊2*q/((b:ℝ)*t)⌋₊) :
    Nonempty (ChanAdvance P ((b:ℝ)*t) (fun h=>actualChartFrequency (c h) (a h)) b
      ((p:ℝ)*(chanMaxCross P.P (fun h=>actualChartFrequency (c h) (a h)):ℝ)+
          2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+
          4*(b:ℝ)*(Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F)))*t^(α (r+1)))) := by
  let cap:=⌊2*q/((b:ℝ)*t)⌋₊
  let ξ(h:H):=actualChartFrequency (c h) (a h)
  let A:=Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F))
  have hA:0 ≤ A:=by dsimp[A,chanVertexCoeff,chanArrangementConstant];positivity
  obtain ⟨hcap,hcapU,hqdiv,hPdiv⟩:=chanBalance_capacity ht hb hqt
  have hcapR:0 < (cap:ℝ):=by exact_mod_cast hcap
  have hMax (i:P.P.I):(Fintype.card (P.P.fiber i):ℝ)/cap ≤ 3*(b:ℝ)/2:=
    (div_le_div_of_nonneg_right (P.hCap i) hcapR.le).trans hPdiv
  obtain ⟨D,hD⟩:=chanGlobalRefine_exists P.P a c hd hb hm hGrowth hKb hPenalty hCap hMax
  let P':ChanBalancedPartition (r+1) F Q y q ((b:ℝ)*t) := {
    P:=P.P.combine D
    hSize:=by
      refine (P.P.combine_card D).trans ?_
      have h1:=mul_le_mul_of_nonneg_right P.hSize (show 0 ≤ (b:ℝ)/4 by positivity)
      have h2: (Fintype.card Q:ℝ)/cap ≤ 3*((b:ℝ)*t)/4 :=
        (div_le_div_of_nonneg_right hCardQ hcapR.le).trans hqdiv
      linarith
    hCap:=by
      intro i
      have H:=P.P.combine_fiber_card D i
      rw [H]
      exact (Nat.cast_le.mpr ((D i.1).hCap i.2)).trans hcapU
  }
  refine ⟨{next:=P',parent:=Sigma.fst,hPath:=fun _=>rfl,hBranch:=?_,hCross:=?_}⟩
  · intro i
    rw [P.P.combine_parent_card D i]
    have H : (Fintype.card (D i).D.I:ℝ) ≤ 2*(b:ℝ) := by linarith [(D i).hCount,hMax i,Nat.cast_nonneg (α:=ℝ) b]
    exact_mod_cast H
  · have hα:0 ≤ α (r+1):=(tree_exponents_order hd).1.le.trans
        (tree_exponents_order hd).2.1.le |>.trans (tree_exponents_order hd).2.2.le
    have H := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) (Fintype.card P.P.I)) P.hSize hα
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ 4*(b:ℝ)*A by positivity)
    change (chanMaxCross (P.P.combine D) ξ:ℝ) ≤ _
    exact hD.trans (by dsimp[ξ,A] at *; linarith)

end
end R411
