import R411.ChanPartitionRefinement
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

lemma chanCrossCount_combine {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) {b cap:ℕ} (D:∀ i:P.I,ChanChildCells P i b cap)
    (ξ:DVec (d+1)) :
    chanCrossCount (P.combine D).cell ξ=∑ i:P.I,chanCrossCount (D i).D.cell ξ := by
  classical
  unfold chanCrossCount
  simp_rw [Finset.card_filter]
  change (∑ j:Σ i:P.I,(D i).D.I,if ξ∈actualCrossMask ((D j.1).D.cell j.2) then 1 else 0)=_
  rw [Fintype.sum_sigma]

def chanMaxCross {d F:ℕ} {Q H:Type} [Fintype Q] [Fintype H] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (ξ:H→DVec (d+1)) : ℕ :=
    Finset.univ.sup (fun h=>chanCrossCount P.cell (ξ h))

lemma chanMaxCross_le_card {d F:ℕ} {Q H:Type} [Fintype Q] [Fintype H] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (ξ:H→DVec (d+1)) :
    chanMaxCross P ξ ≤ Fintype.card P.I := by
  apply Finset.sup_le
  intro h hh
  exact Finset.card_le_univ _

/-- Refine one complete synchronous finite level, retaining the global
weighted crossing count. The only independent nonanalytic input is
the capacity splitting of the actual triangulations. -/
theorem chanGlobalRefine_exists {r F b m p cap:ℕ} {Q H:Type}
    [Fintype Q] [Fintype H] [Nonempty H] {y:Q→DVec (r+1)}
    (P:ChanPartitionCells (r+1) F Q y) (a:H→DVec (r+1)) (c:H→ℝ)
    (hd:2 ≤ r+1) (hb:0 < b) (hm:r+1 ≤ m)
    (hGrowth:∀ N ≤ b,8*chanPatternCap (r+2) (r+2) N ≤ 2^m)
    (hKb:chanArrangementConstant (r+1) F ≤ (b:ℝ)/4)
    (hPenalty:Real.exp 2*(16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) F)) ≤ (p:ℝ)/(b:ℝ))
    (hCap:ChanCapacityReceiver P b cap)
    (hMax:∀ i:P.I,(Fintype.card (P.fiber i):ℝ)/cap ≤ 3*(b:ℝ)/2) :
    ∃ D:∀ i:P.I,ChanChildCells P i b cap,
        (chanMaxCross (P.combine D) (fun h=>actualChartFrequency (c h) (a h)):ℝ) ≤ 
          (p:ℝ)*(chanMaxCross P (fun h=>actualChartFrequency (c h) (a h)):ℝ)+
          2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+
          4*(b:ℝ)*(Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F)))*
             (Fintype.card P.I:ℝ)^(α (r+1)) := by
  classical
  let ξ(h:H):=actualChartFrequency (c h) (a h)
  let A:=Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F))
  have hA:0 ≤ A := by dsimp[A,chanVertexCoeff,chanArrangementConstant];positivity
  let R:=chanPartitionReceiver P a c hd hb hm hGrowth hKb hPenalty hCap hMax
  obtain ⟨t,ht,hT⟩:=chanDeterministicCrossings (chanPartitionCross P ξ) R hb (by omega : 0 < r+1) hA Finset.univ
  let D(i:P.I):ChanChildCells P i b cap:=t ⟨i,Finset.mem_univ _⟩
  refine ⟨D,?_⟩
  have hSum (h:H) : (∑ i:P.I,(chanCrossCount (D i).D.cell (ξ h):ℝ)) ≤ 
      (∑ i:P.I,if chanPartitionCross P ξ i h then (p:ℝ) else 0)+
      2*(b:ℝ)*(Real.log (Fintype.card H:ℝ)+
        ∑ j∈Finset.range (Fintype.card P.I),A/((j+1:ℕ):ℝ)^(((r+1:ℕ):ℝ)⁻¹)) := by
    have H:=hT h
    change (∑ i:↥(Finset.univ:Finset P.I),(R.crossings i.val (t i) h:ℝ)) ≤ _ at H
    simp only [Finset.card_univ] at H
    -- identify subtype-univ sum with ambient sum.
    let E : ↥(Finset.univ:Finset P.I)≃P.I:=⟨Subtype.val,fun i=>⟨i,Finset.mem_univ i⟩,fun i=>Subtype.ext rfl,fun _=>rfl⟩
    have H1:=E.sum_comp (fun i:P.I=>(chanCrossCount (D i).D.cell (ξ h):ℝ))
    have H2:=E.sum_comp (fun i:P.I=>if chanPartitionCross P ξ i h then (p:ℝ) else 0)
    rw [←H1,←H2]
    exact H
  have hAcount : (∑ j∈Finset.range (Fintype.card P.I),A/((j+1:ℕ):ℝ)^(((r+1:ℕ):ℝ)⁻¹)) ≤ 
      2*A*(Fintype.card P.I:ℝ)^(α (r+1)) := by
    simp_rw [div_eq_mul_inv,←Real.rpow_neg (Nat.cast_nonneg _),←Finset.mul_sum]
    have H:=mul_le_mul_of_nonneg_left (chanReciprocalPower_sum (r+1) (Fintype.card P.I) hd) hA
    simpa [α,one_div,mul_assoc,mul_comm,mul_left_comm] using H
  have hC (h:H) : (∑ i:P.I,if chanPartitionCross P ξ i h then (p:ℝ) else 0) =
      (p:ℝ)*(chanCrossCount P.cell (ξ h):ℝ) := by
    unfold chanPartitionCross chanCrossCount
    simp_rw [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp_all
  have hU (h:H):(chanCrossCount (P.combine D).cell (ξ h):ℝ) ≤ 
      (p:ℝ)*(chanMaxCross P ξ:ℝ)+2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+4*(b:ℝ)*A*(Fintype.card P.I:ℝ)^(α (r+1)) := by
    rw [chanCrossCount_combine,Nat.cast_sum]
    have H:=hSum h
    rw [hC] at H
    have H1: (chanCrossCount P.cell (ξ h):ℝ) ≤ (chanMaxCross P ξ:ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup (f:=fun h=>chanCrossCount P.cell (ξ h)) (Finset.mem_univ h))
    nlinarith only [H,mul_le_mul_of_nonneg_left H1 (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_left hAcount (show 0 ≤ 2*(b:ℝ) by positivity)]
  obtain ⟨h,hh,hMax'⟩:=(Finset.univ:Finset H).exists_max_image (fun h=>chanCrossCount (P.combine D).cell (ξ h)) Finset.univ_nonempty
  have hEq:chanMaxCross (P.combine D) ξ=chanCrossCount (P.combine D).cell (ξ h) := by
    unfold chanMaxCross
    exact le_antisymm (Finset.sup_le hMax') (Finset.le_sup (f:=fun h=>chanCrossCount (P.combine D).cell (ξ h)) hh)
  simpa [hEq,ξ,A] using hU h

/-- Exact uniform capacity arithmetic when t'=b*t ≤ q. The integer floor
cost is at least 4/3 times the ideal mean, leaving one quarter of the
new-level cell budget for triangulation. -/
lemma chanCapacity_floor {q T:ℝ} (hT:0 < T) (hq:T ≤ q) :
    (4/3:ℝ)*(q/T) ≤ (⌊2*q/T⌋₊:ℝ) := by
  let x:=q/T
  have hx:1 ≤ x:=(le_div_iff₀ hT).mpr (by linarith)
  have hEq:2*q/T=2*x:=by dsimp[x];ring
  rw [hEq]
  by_cases H:x ≤ 3/2
  · have hC:2 ≤ ⌊2*x⌋₊ := Nat.le_floor (by norm_num;linarith)
    have hCr:(2:ℝ) ≤ (⌊2*x⌋₊:ℝ) := by exact_mod_cast hC
    linarith
  · have hC := Nat.lt_floor_add_one (2*x)
    linarith

end
end R411
