import Caloric.ActualJWInfinityGridTranslate
import Caloric.ActualJWGridInclusion

/-! Literal compact initial pieces inside pairwise separated closed
cells. Choose one extra period-width and inner-anchor margin, so
even original pieces on the grid boundary are separated. An initial
zero-capacity compact piece is a separate issue handled by the actual
finite-energy deletion, never discarded by a half-open convention.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory
open JWGridSquare
set_option maxHeartbeats 1400000

theorem jw_closedSquare_disjoint_of_extra_annulus {N k:ℕ}{P Q:JWGridSquare N}
    (h:Disjoint (P.expanded (k+1)) Q.cell):
    Disjoint (P.closedSquare k) (Q.closedSquare 0):=by
  obtain ⟨i,hi⟩:=separatedBy_of_disjoint h
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hP:= (mem_closedSquare_iff P k x).mp hx i
  have hQ:= (mem_closedSquare_iff Q 0 x).mp hy i
  have hPos:0<(P.unitSide:ℝ):=by exact_mod_cast P.unitSide_pos
  unfold lower upper at hP hQ
  push_cast at hP hQ hi
  rcases le_total (P.center i) (Q.center i) with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hi
    unfold JWGridSquare.center at hi
    nlinarith [hP.2,hQ.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at hi
    unfold JWGridSquare.center at hi
    nlinarith [hP.1,hQ.2]

def jwPaddedGridBoundary (N:ℕ)(K:Set ℂ):Set (Fin 2→ℝ):=
  jwGridChart (jwMesh N) '' jwBoundaryImage K

def jwPaddedGridAnchor (N:ℕ):Set (Fin 2→ℝ):=
  jwGridChart (jwMesh N) '' closedBall (0:ℂ) (jwMesh N/4)

def jwPaddedGridOriginal {N B:ℕ}(hB:0<B)(S:Finset (JWGridSquare N))
    (K:Set ℂ)(c:Fin 2→Fin B):Set (Fin 2→ℝ):=
  paddedColorCarrier hB S (jwPaddedGridBoundary N K) (jwPaddedGridAnchor N) c

def jwPaddedGridCells {N B:ℕ}(hB:0<B)(S:Finset (JWGridSquare N))
    (K:Set ℂ)(c:Fin 2→Fin B):Finset (JWGridSquare N):=
  paddedColorCells hB S (jwPaddedGridBoundary N K) c

def jwPaddedGridPiece (N:ℕ)(K:Set ℂ)(P:JWGridSquare N):Set (Fin 2→ℝ):=
  paddedColorPiece N (jwPaddedGridBoundary N K) (jwPaddedGridAnchor N) P

theorem jwPaddedGridOriginal_union {N B:ℕ}(hB:0<B)(S:Finset (JWGridSquare N))
    (K:Set ℂ)(c:Fin 2→Fin B):
    jwPaddedGridOriginal hB S K c=⋃P∈jwPaddedGridCells hB S K c,jwPaddedGridPiece N K P:=rfl

theorem jwPaddedGridPiece_compact {N:ℕ}{K:Set ℂ}(hK:IsCompact K){r:ℝ}
    (hr:0<r)(hInner:ball 0 r⊆K)(P:JWGridSquare N):
    IsCompact (jwPaddedGridPiece N K P):=by
  unfold jwPaddedGridPiece paddedColorPiece
  split
  · exact (isCompact_closedBall (0:ℂ) _).image (jwGridChart_continuous _)
  · exact ((jw_boundary_image_compact hK hr hInner).image
      (jwGridChart_continuous _)).inter_right (closedSquare_closed P 0)

theorem jwPaddedGridPiece_closed {N:ℕ}(K:Set ℂ)(P:JWGridSquare N):
    jwPaddedGridPiece N K P⊆P.closedSquare 0:=by
  unfold jwPaddedGridPiece paddedColorPiece
  split
  · rename_i h
    subst P
    exact (jwGridChart_pad_inside_anchor (jwMesh_pos N) N).trans
      (cell_subset_closedSquare (anchor N))
  · exact inter_subset_right

theorem jwPaddedGridCells_fine {N B:ℕ}(hB:0<B)(S:Finset (JWGridSquare N))
    (hS:∀P∈S,P.level.val=N)(K:Set ℂ)(c:Fin 2→Fin B):
    ∀P∈jwPaddedGridCells hB S K c,P.level.val=N:=by
  intro P hP
  rcases Finset.mem_insert.mp hP with he|he
  · subst P
    exact fine_level N (fun _=>0)
  · exact hS P (Finset.mem_filter.mp he).1

theorem jwPaddedGridCells_closed_annuli {N B k:ℕ}(hB:0<B)(hk:k+2≤B)
    (S:Finset (JWGridSquare N))(hS:∀P∈S,P.level.val=N){K:Set ℂ}(hK:IsCompact K)
    {r:ℝ}(hr:0<r)(hInner:ball 0 r⊆K)
    (hSmall:2*((k:ℝ)+3)*jwMesh N≤r)(c:Fin 2→Fin B):
    ∀P∈jwPaddedGridCells hB S K c,∀Q∈jwPaddedGridCells hB S K c,
      P≠Q→Disjoint (P.closedSquare k) (Q.closedSquare 0):=by
  have hFar:∀x∈jwPaddedGridBoundary N K,
      ∃i:Fin 2,((k+1:ℕ):ℝ)+2≤|x i-(1/2:ℝ)|:=by
    rintro x ⟨z,hz,rfl⟩
    exact jwGridChart_far (jwMesh_pos N) z
      (jw_boundary_image_separated_inner hK hr hInner z hz) (k+1)
      (by push_cast;convert hSmall using 1 <;> ring)
  intro P hP Q hQ hne
  exact jw_closedSquare_disjoint_of_extra_annulus
    (paddedColorCells_annuli hB (show (k+1)+1≤B by omega) S hS
      (jwPaddedGridBoundary N K) hFar c P hP Q hQ hne)

theorem jwPaddedGridOriginal_centered {N B:ℕ}(hB:0<B)(S:Finset (JWGridSquare N))
    (K:Set ℂ)(c:Fin 2→Fin B):
    jwGridCentered N '' jwPaddedGridOriginal hB S K c=
      jwPaddedPhysicalClass (jwMesh N) hB S K c:=rfl

theorem jwPaddedGridOriginal_inner {N B:ℕ}(hB:0<B)(S:Finset (JWGridSquare N))
    (K:Set ℂ)(c:Fin 2→Fin B):
    closedBall (0:ℂ) (jwMesh N/4)⊆jwGridCentered N '' jwPaddedGridOriginal hB S K c:=by
  have hSub:jwPaddedGridAnchor N⊆jwPaddedGridOriginal hB S K c:=
    paddedColorCarrier_contains_anchor hB S (jwPaddedGridBoundary N K) (jwPaddedGridAnchor N) c
  have h:=image_mono (f:=jwGridCentered N) hSub
  change jwGridUnchart (jwMesh N) '' (jwGridChart (jwMesh N) '' closedBall (0:ℂ) (jwMesh N/4))
    ⊆_ at h
  rwa [jwGridChartImage_back (jwMesh_pos N).ne'] at h

theorem jwPaddedGridOriginal_has_inner {N B:ℕ}(hB:0<B)(S:Finset (JWGridSquare N))
    (K:Set ℂ)(c:Fin 2→Fin B):HasGridInnerBall N (jwPaddedGridOriginal hB S K c):=
  ⟨jwGridShift N,jwMesh N/4,div_pos (jwMesh_pos N) (by norm_num),jwGridCenteredImage_closedBall N
      (ball_subset_closedBall.trans (jwPaddedGridOriginal_inner hB S K c))⟩

end Caloric.Actual
