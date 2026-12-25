import R411.ChanPartitionData
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

/-- Capacity-only geometric interface. It demands actual assigned
subcells, independent of all hyperplane weights; the caller constructs
the triangulation and weighted crossing proof. -/
def ChanCapacityReceiver {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (b cap:ℕ) : Prop :=
    ∀ i:P.I,∀ {M:ℕ} (η:Fin M→Fin (d+1)→DVec d),
      (M:ℝ)  ≤  (b:ℝ)/4 →
      (∀ j,AffineIndependent ℝ (η j)) →
      (∀ j,convexHull ℝ (range (η j))⊆P.cell i) →
      (⋃ j,convexHull ℝ (range (η j)))=P.cell i →
      (∀ j k,j≠k→Disjoint (interior (convexHull ℝ (range (η j)))) (interior (convexHull ℝ (range (η k))))) →
      ∃ D:ChanChildCells P i b cap,∀ j:D.D.I,∃ l,D.D.cell j⊆convexHull ℝ (range (η l))

def chanCrossCount {d:ℕ} {I:Type} [Fintype I] (C:I→Set (DVec d)) (ξ:DVec (d+1)) : ℕ :=
    (Finset.univ.filter (fun j=>ξ∈actualCrossMask (C j))).card

lemma chanWeighted_crossCount_sum {d:ℕ} {H I:Type} [Fintype H] [Fintype I]
    (C:I→Set (DVec d)) (ξ:H→DVec (d+1)) (w:H→ℝ) (b:ℕ) :
    (∑ h,w h*((chanCrossCount C (ξ h):ℝ)/(b:ℝ))) =
      (∑ j:I,∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask (C j)),w h)/(b:ℝ) := by
  classical
  unfold chanCrossCount
  simp_rw [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,←mul_div_assoc,Finset.mul_sum]
  rw [←Finset.sum_div,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h hh
  split_ifs <;> ring

lemma chanLocal_weight_sum_subcell {d:ℕ} {H:Type} [Fintype H] (ξ:H→DVec (d+1))
    (w:H→ℝ) (hw:∀ h,0  ≤  w h) {C B:Set (DVec d)} (hCB:C⊆B) :
    (∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask C),w h)  ≤  
      ∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask B),w h := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun h _ _=>hw h)
  intro h hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,chanCrossMask_mono hCB (Finset.mem_filter.mp hh).2⟩

def chanPartitionCross {d F:ℕ} {Q H:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (ξ:H→DVec (d+1)) (i:P.I) (h:H) : Bool :=
    decide (ξ h∈actualCrossMask (P.cell i))



/-- Geometric construction of the deterministic weighted receiver from
the now-proved sample net and arrangement, plus the independent
capacity-splitting result. No crossing bound is assumed. -/
def chanPartitionReceiver {r F b m p cap:ℕ} {Q H:Type}
    [Fintype Q] [Fintype H] {y:Q→DVec (r+1)}
    (P:ChanPartitionCells (r+1) F Q y)
    (a:H→DVec (r+1)) (c:H→ℝ)
    (hd:2  ≤  r+1) (hb:0 < b) (hm:r+1  ≤  m)
    (hGrowth:∀ N  ≤  b,8*chanPatternCap (r+2) (r+2) N  ≤  2^m)
    (hKb:chanArrangementConstant (r+1) F  ≤  (b:ℝ)/4)
    (hPenalty:Real.exp 2*(16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) F)) ≤ (p:ℝ)/(b:ℝ))
    (hCap:ChanCapacityReceiver P b cap)
    (hMax:∀ i:P.I,(Fintype.card (P.fiber i):ℝ)/cap ≤ 3*(b:ℝ)/2) :
    ChanLocalWeightedReceiver H P.I b p (chanPartitionCross P (fun h=>actualChartFrequency (c h) (a h))) (r+1)
      (Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F))) where
  Result i:=ChanChildCells P i b cap
  crossings i D h:=chanCrossCount D.D.cell (actualChartFrequency (c h) (a h))
  X i w:=chanVertexWeight a c (P.cell i) (fun h=>max 0 (w h))
  hX i w:=chanVertexWeight_nonneg _ _ _ _ (fun h=>le_max_left _ _)
  hXsum:=by
    intro s w hw
    have hClamp:(fun h=>max 0 (w h))=w:=funext fun h=>max_eq_right (hw h).le
    rw [hClamp]
    exact chanVertexWeight_sum_le a c P.cell s (fun i _ j _ h=>P.hDisj i j h) w (fun h=>(hw h).le)
  hResult := by
    intro i w hw
    let ξ (h:H):=actualChartFrequency (c h) (a h)
    let K:=chanArrangementConstant (r+1) F
    let X:=chanVertexWeight a c (P.cell i) w
    let W:=∑ h,w h*(if chanPartitionCross P ξ i h then 1 else 0)
    let AV:=16*(m:ℝ)*2*chanVertexCoeff (r+1) b K
    let BD:=16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b K
    have hX:0 ≤ X:=chanVertexWeight_nonneg a c (P.cell i) w (fun h=>(hw h).le)
    have hK:0 < K:=by dsimp[K,chanArrangementConstant];positivity
    have hAV:0 ≤ AV:=by dsimp[AV,chanVertexCoeff];positivity
    have hBD:0 ≤ BD:=by dsimp[BD,chanBoundaryCoeff];positivity
    have hW:0 ≤ W:=Finset.sum_nonneg (fun h _=>mul_nonneg (hw h).le (by split_ifs <;> norm_num))
    obtain ⟨R,hBound⟩:=P.hBound i
    obtain ⟨M,η,hM,hAI,hSub,hCover,hDisj,hMass⟩:=chanLocalCut_exists hd hb hm hGrowth hKb a c w hw
      (P.a i) (P.c i) (P.hA i) (P.hInt i) R hBound
    obtain ⟨D,hD⟩:=hCap i η hM hAI hSub hCover hDisj
    let ell (h:H):=chanCrossCount D.D.cell (ξ h)
    have hB : (Fintype.card D.D.I:ℝ) ≤ 2*(b:ℝ) := by linarith [D.hCount,hMax i]
    have hEll (h:H) : (ell h:ℝ) ≤ 2*(b:ℝ) := (Nat.cast_le.mpr (Finset.card_le_univ _)).trans hB
    have hZero (h:H) (hh:chanPartitionCross P ξ i h=false) : ell h=0 := by
      unfold ell chanCrossCount
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have H := chanCrossMask_mono (D.sub j) (Finset.mem_filter.mp hj).2
      have hH : chanPartitionCross P ξ i h=true := by simp [chanPartitionCross,H]
      rw [hh] at hH
      contradiction
    have hW' : (∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask (P.cell i)),w h)=W := by
      rw [Finset.sum_filter]
      unfold W chanPartitionCross
      apply Finset.sum_congr rfl
      intro h hh
      by_cases Hh:ξ h∈actualCrossMask (P.cell i) <;> simp [Hh]
    have hSingle (j:D.D.I) : (∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask (D.D.cell j)),w h) ≤ 
        16*(m:ℝ)*(chanVertexCoeff (r+1) b K*X^(((r+1:ℕ):ℝ)⁻¹)+chanBoundaryCoeff (r+1) b K*W) := by
      obtain ⟨l,hl⟩:=hD j
      apply (chanLocal_weight_sum_subcell ξ w (fun h=>(hw h).le) hl).trans
      have H:=hMass l
      change _ ≤ 16*(m:ℝ)*(chanVertexCoeff (r+1) b K*X^(((r+1:ℕ):ℝ)⁻¹)+
        chanBoundaryCoeff (r+1) b K*(∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask (P.cell i)),w h)) at H
      rwa [hW'] at H
    have hConflict : (∑ h,w h*((ell h:ℝ)/(b:ℝ))) ≤ AV*X^(((r+1:ℕ):ℝ)⁻¹)+BD*W := by
      rw [chanWeighted_crossCount_sum]
      let U:=16*(m:ℝ)*(chanVertexCoeff (r+1) b K*X^(((r+1:ℕ):ℝ)⁻¹)+chanBoundaryCoeff (r+1) b K*W)
      have hU:0 ≤ U:=by dsimp[U,chanBoundaryCoeff,chanVertexCoeff];positivity
      have hS : (∑ j:D.D.I,∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask (D.D.cell j)),w h) ≤ 
          (Fintype.card D.D.I:ℝ)*U := by
        calc
          _ ≤ ∑ j:D.D.I,U := Finset.sum_le_sum (fun j _=>hSingle j)
          _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hB0:0 < (b:ℝ):=by exact_mod_cast hb
      calc
        _ ≤ ((Fintype.card D.D.I:ℝ)*U)/(b:ℝ) := div_le_div_of_nonneg_right hS hB0.le
        _ ≤ (2*(b:ℝ)*U)/(b:ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB hU) hB0.le
        _=AV*X^(((r+1:ℕ):ℝ)⁻¹)+BD*W := by dsimp[AV,BD,U];field_simp;ring
    refine ⟨D,hZero,?_⟩
    have hClamp:(fun h=>max 0 (w h))=w:=funext fun h=>max_eq_right (hw h).le
    rw [hClamp]
    exact chanConflict_to_penalty b p hb w (fun h=>(hw h).le) (chanPartitionCross P ξ i) ell
      2 AV BD (X^(((r+1:ℕ):ℝ)⁻¹)) hAV hBD (Real.rpow_nonneg hX _) hEll hPenalty hConflict

end
end R411
