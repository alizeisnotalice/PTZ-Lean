import Caloric.ActualJWFiniteFineGrid

/-! Pad every finite periodic class by one actual small closed disk
deep inside the original compact interior. It occupies a common
fine cell separated from all genuine boundary cells. This retains
nonempty interior in every class; no uniform bound on the cardinal
of boundary cells is used, only the fixed B² palette. Source-only. -/
noncomputable section
open scoped Classical BigOperators
namespace Caloric.Actual
open Set Metric
namespace JWGridSquare
variable {N B:ℕ}

theorem closedSquare_closed (Q:JWGridSquare N)(k:ℕ):IsClosed (Q.closedSquare k):=by
  have he:Q.closedSquare k=⋂i:Fin 2,{x:Fin 2→ℝ|
      (((Q.index i-(k:ℤ))*Q.unitSide:ℤ):ℝ)≤x i∧
      x i≤(((Q.index i+(k:ℤ)+1)*Q.unitSide:ℤ):ℝ)}:=by
    ext x
    simp [closedSquare]
  rw [he]
  exact isClosed_iInter (fun i=>(isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const))

theorem cell_subset_closedSquare (Q:JWGridSquare N):Q.cell⊆Q.closedSquare 0:=
  fun x hx i=>⟨(hx i).1,(hx i).2.le⟩

theorem fine_closed_coordinate {Q:JWGridSquare N}(hQ:Q.level.val=N)
    {x:Fin 2→ℝ}(hx:x∈Q.closedSquare 0)(i:Fin 2):
    |x i-Q.center i|≤1/2:=by
  have hh:=hx i
  have hU:=side_of_level_max Q hQ
  simp only [Int.ofNat_zero,sub_zero,add_zero,hU,mul_one,Int.cast_add,Int.cast_one] at hh
  rw [abs_le]
  unfold center
  rw [hU,Int.cast_one,mul_one]
  constructor <;> linarith [hh.1,hh.2]

/-- The common anchor cell is strictly separated from any fine closed
cell meeting the genuine boundary far from the anchor. -/
theorem fine_boundary_anchor_separated {E:Set (Fin 2→ℝ)}{Q:JWGridSquare N}{k:ℕ}
    (hQ:Q.level.val=N)
    (hFar:∀x∈E,∃i:Fin 2,(k:ℝ)+2≤|x i-(1/2:ℝ)|)
    (hMeet:(E∩Q.closedSquare 0).Nonempty):
    Q.separatedBy (anchor N) k:=by
  obtain ⟨x,hxE,hxQ⟩:=hMeet
  obtain ⟨i,hi⟩:=hFar x hxE
  have hu:=fine_closed_coordinate hQ hxQ i
  have hT:|x i-(1/2:ℝ)|≤|x i-Q.center i|+|Q.center i-(1/2:ℝ)|:=by
    rw [show x i-(1/2:ℝ)=(x i-Q.center i)+(Q.center i-(1/2:ℝ)) by ring]
    exact abs_add_le _ _
  refine ⟨i,?_⟩
  rw [side_of_level_max Q hQ,show (anchor N).unitSide=1 from fine_side N (fun _=>0),Int.cast_one,anchor_center]
  linarith

def colorBoundaryCells (hB:0<B)(S:Finset (JWGridSquare N))(E:Set (Fin 2→ℝ))
    (c:Fin 2→Fin B):Finset (JWGridSquare N):=
  S.filter (fun Q=>Q.colorFin hB=c∧(E∩Q.closedSquare 0).Nonempty)

def paddedColorCells (hB:0<B)(S:Finset (JWGridSquare N))(E:Set (Fin 2→ℝ))
    (c:Fin 2→Fin B):Finset (JWGridSquare N):=
  insert (anchor N) (colorBoundaryCells hB S E c)

def paddedColorPiece (N:ℕ)(E T:Set (Fin 2→ℝ))(Q:JWGridSquare N):Set (Fin 2→ℝ):=
  if Q=anchor N then T else E∩Q.closedSquare 0

def paddedColorCarrier (hB:0<B)(S:Finset (JWGridSquare N))(E T:Set (Fin 2→ℝ))
    (c:Fin 2→Fin B):Set (Fin 2→ℝ):=
  ⋃Q∈paddedColorCells hB S E c,paddedColorPiece N E T Q

theorem paddedColorCells_annuli (hB:0<B){k:ℕ}(hk:k+1≤B)
    (S:Finset (JWGridSquare N))(hS:∀Q∈S,Q.level.val=N)(E:Set (Fin 2→ℝ))
    (hFar:∀x∈E,∃i:Fin 2,(k:ℝ)+2≤|x i-(1/2:ℝ)|)(c:Fin 2→Fin B):
    ∀P∈paddedColorCells hB S E c,∀Q∈paddedColorCells hB S E c,
      P≠Q→Disjoint (P.expanded k) Q.cell:=by
  intro P hp Q hq hne
  have hP:=Finset.mem_insert.mp hp
  have hQ:=Finset.mem_insert.mp hq
  rcases hP with rfl|hp
  · rcases hQ with rfl|hq
    · exact (hne rfl).elim
    · obtain ⟨hQS,_,hQMeet⟩:=Finset.mem_filter.mp hq
      have hSep:=fine_boundary_anchor_separated (hS Q hQS) hFar hQMeet
      have hLev:Q.level≤(anchor N).level:=(show Q.level=(anchor N).level from Fin.ext (hS Q hQS)).le
      exact separation_disjoint_cells (separatedBy_reverse_of_smaller hLev hSep)
  · obtain ⟨hPS,hPC,hPMeet⟩:=Finset.mem_filter.mp hp
    rcases hQ with rfl|hq
    · exact separation_disjoint_cells (fine_boundary_anchor_separated (hS P hPS) hFar hPMeet)
    · obtain ⟨hQS,hQC,_⟩:=Finset.mem_filter.mp hq
      have hLev:P.level=Q.level:=Fin.ext ((hS P hPS).trans (hS Q hQS).symm)
      exact periodic_annulus_empty hk hLev hne (colorFin_equal hB (hPC.trans hQC.symm))

theorem paddedColorCarrier_contains_anchor (hB:0<B)(S:Finset (JWGridSquare N))
    (E T:Set (Fin 2→ℝ))(c:Fin 2→Fin B):
    T⊆paddedColorCarrier hB S E T c:=by
  intro x hx
  apply mem_iUnion.mpr
  refine ⟨anchor N,mem_iUnion.mpr ⟨Finset.mem_insert_self _ _,?_⟩⟩
  simpa [paddedColorPiece] using hx

theorem paddedColorCarrier_compact (hB:0<B)(S:Finset (JWGridSquare N))
    {E T:Set (Fin 2→ℝ)}(hE:IsCompact E)(hT:IsCompact T)(c:Fin 2→Fin B):
    IsCompact (paddedColorCarrier hB S E T c):=by
  apply (paddedColorCells hB S E c).finite_toSet.isCompact_biUnion
  intro Q hQ
  unfold paddedColorPiece
  by_cases h:Q=anchor N
  · simpa [h] using hT
  · simpa [h] using hE.inter_right (closedSquare_closed Q 0)

theorem paddedColorCarrier_subset (hB:0<B)(S:Finset (JWGridSquare N))
    {K E T:Set (Fin 2→ℝ)}(hE:E⊆K)(hT:T⊆K)(c:Fin 2→Fin B):
    paddedColorCarrier hB S E T c⊆K:=by
  intro x hx
  obtain ⟨Q,hQ⟩:=mem_iUnion.mp hx
  obtain ⟨hQS,hxQ⟩:=mem_iUnion.mp hQ
  unfold paddedColorPiece at hxQ
  split at hxQ
  · exact hT hxQ
  · exact hE hxQ.1

theorem paddedColorCarrier_covers (hB:0<B){k:ℕ}
    (S:Finset (JWGridSquare N))(hS:∀Q∈S,Q.level.val=N)
    {E T:Set (Fin 2→ℝ)}(hCov:E⊆⋃Q∈S,Q.cell)
    (hFar:∀x∈E,∃i:Fin 2,(k:ℝ)+2≤|x i-(1/2:ℝ)|):
    E⊆⋃c:(Fin 2→Fin B),paddedColorCarrier hB S E T c:=by
  intro x hx
  obtain ⟨Q,hQ⟩:=mem_iUnion.mp (hCov hx)
  obtain ⟨hQS,hxQ⟩:=mem_iUnion.mp hQ
  have hxQ':x∈Q.closedSquare 0:=cell_subset_closedSquare Q hxQ
  have hNe:Q≠anchor N:=by
    intro h
    subst Q
    obtain ⟨i,hi⟩:=hFar x hx
    have hA:=fine_closed_coordinate (fine_level N (fun _=>0)) hxQ' i
    rw [show (fine N (fun _=>0)).center i=1/2 from anchor_center N i] at hA
    linarith
  let c:=Q.colorFin hB
  refine mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨Q,mem_iUnion.mpr ⟨?_,?_⟩⟩⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hQS,rfl,x,hx,hxQ'⟩)
  · simpa [paddedColorPiece,hNe] using (show x∈E∩Q.closedSquare 0 from ⟨hx,hxQ'⟩)

end JWGridSquare
end Caloric.Actual
