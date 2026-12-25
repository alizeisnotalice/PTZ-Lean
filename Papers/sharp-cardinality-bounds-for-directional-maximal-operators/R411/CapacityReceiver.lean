import R411.CapacityPadding
import R411.ChanPartitionRefinement
namespace R411
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2400000

/-- The actual capacity-receiver required by the global Chan recursion,
with a common padded facet count F≥d+3. -/
theorem chanCapacityReceiver_actual {d F b cap:ℕ} (hd:0<d)(hF:d+3≤F)(cap0:0<cap)
    {Q:Type}[Fintype Q]{y:Q→DVec d}(inj:Function.Injective y)
    (P:ChanPartitionCells d F Q y):ChanCapacityReceiver P b cap:=by
  intro i M η hM hAI hSub hCover hDisj
  obtain ⟨R,hR⟩:=P.hBound i
  have bound (l:Fin M)(x:DVec d)(hx:x∈convexHull ℝ (range (η l))):‖x‖≤R :=
    hR x (hSub l hx)
  have cover (q:P.fiber i): ∃ l,y q.val∈convexHull ℝ (range (η l)):=by
    have H:=P.hMem q.val
    have eq:P.path q.val=i:=q.property
    rw [eq] at H
    change y q.val∈P.cell i at H
    rw [←hCover] at H
    exact mem_iUnion.mp H
  obtain ⟨I,instI,assign,parent,A,e,count,surj,capBound,nonzero,sub,int,mem,disjoint⟩:=
    Capacity.simplex_family_capacity hd cap0 η hAI hDisj R bound (fun q:P.fiber i=>y q.val)
      (fun q r he=>Subtype.ext (inj he)) cover
  letI : Fintype I := instI
  let pad:Fin F→Fin (d+3):=Capacity.padIndex (by omega)
  let child (j:I):Set (DVec d):=geometryPolytope (A j ∘ pad) (e j ∘ pad)
  have eq (j:I):child j=geometryPolytope (A j) (e j):=Capacity.pad_polytope (by omega) hF (A j) (e j)
  let D:ChanPartitionCells d F (P.fiber i) (fun q=>y q.val):={
    I:=I
    instI:=instI
    a:=fun j=>A j ∘ pad
    c:=fun j=>e j ∘ pad
    hA:=fun j l=>nonzero j _
    hInt:=fun j=>by change (interior (child j)).Nonempty;rw [eq];exact int j
    hBound:=fun j=>⟨R,fun x hx=>hR x (hSub (parent j) (sub j (eq j ▸ hx)))⟩
    path:=assign
    hSurj:=surj
    hMem:=fun q=>by change y q.val∈child (assign q);rw [eq];exact mem q
    hDisj:=fun j k ne=>by change Disjoint (interior (child j)) (interior (child k));rw [eq,eq];exact disjoint j k ne
  }
  have same (j:D.I):D.cell j=geometryPolytope (A j) (e j):=eq j
  have Dsub (j:D.I):D.cell j⊆P.cell i:=by rw [same];exact (sub j).trans (hSub (parent j))
  let C:ChanChildCells P i b cap:={
    D:=D
    sub:=Dsub
    hCount:=count.trans (by linarith)
    hCap:=fun j=>by
      have H:=capBound j
      unfold ChanPartitionCells.fiber
      convert H using 1
      congr 1
      exact Subsingleton.elim _ _
  }
  exact ⟨C,fun j=>⟨parent j,(same j).symm ▸ sub j⟩⟩
#print axioms chanCapacityReceiver_actual
end
end R411
