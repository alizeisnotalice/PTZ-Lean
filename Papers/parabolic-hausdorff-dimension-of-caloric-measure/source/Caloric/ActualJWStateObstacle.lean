import Caloric.ActualJWStateCapacity
/-! Actual whole-disk realization of the finite geometric stopping
state. The old compact part in the chosen square is literally a
union of whole old disks. Deletion of the closed annulus removes
precisely the unwanted disks and the replacement inserts one disk.
Survivors have a quantitative full annulus separation in Euclidean
physical coordinates. Source-only. -/
noncomputable section
open scoped Classical NNReal ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open Caloric.JWFrostman
namespace JWGridSquare
variable {N:ℕ}

theorem actualDisk_strict_edges {Q:JWGridSquare N}{r:ℝ}
    (hr:r<(Q.unitSide:ℝ)/2){x:Fin 2→ℝ}(hx:x∈Q.actualDisk r):
    ∀i,Q.lower 0 i<x i∧x i<Q.upper 0 i:=by
  intro i
  have hN:‖WithLp.toLp 2 (x-Q.center)‖≤r:=hx
  have hi:|x i-Q.center i|≤r:=by
    have H:|x i-Q.center i|≤‖WithLp.toLp 2 (x-Q.center)‖:=by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2)
        (WithLp.toLp 2 (x-Q.center)) i
    exact H.trans hN
  have hAbs:=abs_le.mp hi
  unfold lower upper center at *
  push_cast
  constructor <;> nlinarith [hAbs.1,hAbs.2,hr]

/-- Strict disks do not even touch another closed expanded box
when the corresponding half-open ownership squares are disjoint. -/
theorem actualDisk_disjoint_closed_expanded {P Q:JWGridSquare N}{r:ℝ}{k:ℕ}
    (hr:r<(P.unitSide:ℝ)/2)(h:Disjoint (Q.expanded k) P.cell):
    Disjoint (Q.closedSquare k) (P.actualDisk r):=by
  obtain ⟨i,hi⟩:=separatedBy_of_disjoint h
  apply Set.disjoint_left.mpr
  intro x hxQ hxP
  have hQ:=(mem_closedSquare_iff Q k x).mp hxQ i
  have hP:=actualDisk_strict_edges hr hxP i
  unfold lower upper at hQ hP
  rcases le_total (Q.center i) (P.center i) with hle|hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hi
    unfold center at hi
    push_cast at hP hQ
    nlinarith [hP.1,hP.2,hQ.1,hQ.2]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hi
    unfold center at hi
    push_cast at hP hQ
    nlinarith [hP.1,hP.2,hQ.1,hQ.2]

/-- Euclidean physical separation of any point outside the
expanded ownership box from its actual physical center. -/
theorem outside_expanded_physical_far (Q:JWGridSquare N)(k:ℕ)
    {x:Fin 2→ℝ}(hx:x∉Q.expanded k):
    ((k:ℝ)+1/2)*Q.side≤
      dist (physicalPoint N x) (physicalPoint N Q.center):=by
  rw [mem_expanded_iff] at hx
  push_neg at hx
  obtain ⟨i,hi⟩:=hx
  have hC:((k:ℝ)+1/2)*(Q.unitSide:ℝ)≤|x i-Q.center i|:=by
    unfold lower upper at hi
    unfold center
    push_cast at hi
    have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
    have hk:0≤(k:ℝ):=by positivity
    by_cases hlo:((Q.index i:ℝ)-(k:ℝ))*(Q.unitSide:ℝ)≤x i
    · have h:=hi hlo
      have ht:0≤x i-((Q.index i:ℝ)+1/2)*(Q.unitSide:ℝ):=by
        nlinarith [mul_nonneg hk hs.le]
      rw [abs_of_nonneg ht]
      nlinarith
    · have h:=lt_of_not_ge hlo
      have ht:x i-((Q.index i:ℝ)+1/2)*(Q.unitSide:ℝ)≤0:=by
        nlinarith [mul_nonneg hk hs.le]
      rw [abs_of_nonpos ht]
      nlinarith
  have hNorm:|x i-Q.center i|≤‖WithLp.toLp 2 (x-Q.center)‖:=by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2)
      (WithLp.toLp 2 (x-Q.center)) i
  rw [dist_eq_norm]
  have hf:physicalPoint N x-physicalPoint N Q.center=
    physicalMesh N • WithLp.toLp 2 (x-Q.center):=by
    unfold physicalPoint
    ext j
    change physicalMesh N*x j-physicalMesh N*Q.center j=
      physicalMesh N*(x j-Q.center j)
    ring
  rw [hf,norm_smul,Real.norm_of_nonneg (physicalMesh_pos N).le]
  unfold side
  have hh:=mul_le_mul_of_nonneg_left (hC.trans hNorm) (physicalMesh_pos N).le
  nlinarith

/-- Actual physical closed square lies in a Euclidean open ball
of radius its side (strict inequality, with √2/2 margin). -/
theorem closed_square_physical_inside (Q:JWGridSquare N)
    {x:Fin 2→ℝ}(hx:x∈Q.closedSquare 0):
    physicalPoint N x∈ball (physicalPoint N Q.center) Q.side:=by
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  have hCoord(i:Fin 2):|x i-Q.center i|≤(Q.unitSide:ℝ)/2:=by
    have hi:=(mem_closedSquare_iff Q 0 x).mp hx i
    unfold lower upper center at *
    push_cast at hi
    exact abs_le.mpr ⟨by nlinarith [hi.1],by nlinarith [hi.2]⟩
  have hSq(i:Fin 2):(x i-Q.center i)^2≤((Q.unitSide:ℝ)/2)^2:=by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hCoord i) 2
  have hN:‖WithLp.toLp 2 (x-Q.center)‖<(Q.unitSide:ℝ):=by
    have hEq:‖WithLp.toLp 2 (x-Q.center)‖^2=
        (x 0-Q.center 0)^2+(x 1-Q.center 1)^2:=by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      rfl
    nlinarith [hEq,hSq 0,hSq 1,norm_nonneg (WithLp.toLp 2 (x-Q.center))]
  rw [mem_ball,dist_eq_norm]
  have hf:physicalPoint N x-physicalPoint N Q.center=
    physicalMesh N • WithLp.toLp 2 (x-Q.center):=by
    unfold physicalPoint
    ext j
    change physicalMesh N*x j-physicalMesh N*Q.center j=
      physicalMesh N*(x j-Q.center j)
    ring
  rw [hf,norm_smul,Real.norm_of_nonneg (physicalMesh_pos N).le]
  unfold side
  simpa [mul_comm] using mul_lt_mul_of_pos_left hN (physicalMesh_pos N)

def insideCells (S:Finset (JWGridSquare N))(Q:JWGridSquare N):Finset (JWGridSquare N):=
  S.filter (fun P=>P.cell⊆Q.cell)

end JWGridSquare
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

def innerObstacle (C:JWStoppingState N k O A)(Q:JWGridSquare N):Set (Fin 2→ℝ):=
  obstacle (insideCells C.active Q) C.radius

def outerObstacle (C:JWStoppingState N k O A)(Q:JWGridSquare N):Set (Fin 2→ℝ):=
  obstacle (survivors C.active Q k) C.radius

theorem innerObstacle_eq_compact_piece
    (C:JWStoppingState N k O A)(hFine:∀P∈O,(P.level:ℕ)=N)
    {Q:JWGridSquare N}(hQ:C.allowedSquare Q):
    C.innerObstacle Q=C.actualObstacle∩Q.closedSquare 0:=by
  ext x
  constructor
  · intro hx
    obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
    obtain ⟨hPs,hxP⟩:=Set.mem_iUnion.mp hP
    have ⟨hp,hPQ⟩:=Finset.mem_filter.mp hPs
    refine ⟨Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨hp,hxP⟩⟩,?_⟩
    exact expanded_subset_closed Q 0 (hPQ (actualDisk_subset_cell (C.small_radius P hp) hxP))
  · rintro ⟨hxOb,hxQ⟩
    obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hxOb
    obtain ⟨hp,hxP⟩:=Set.mem_iUnion.mp hP
    have hPQ:P.cell⊆Q.cell:=by
      rcases cells_nested_or_disjoint P Q with h|h|h
      · exact h
      · exact (C.no_ancestor hFine hQ P hp h).elim
      · exact (Set.disjoint_left.mp
          (actualDisk_disjoint_closed_expanded (C.small_radius P hp) h.symm) hxQ hxP).elim
    exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hp,hPQ⟩,hxP⟩⟩

theorem outerObstacle_disjoint_closed_annulus
    (C:JWStoppingState N k O A)(hFine:∀P∈O,(P.level:ℕ)=N)
    {Q:JWGridSquare N}(hQ:C.allowedSquare Q)
    (hx:∃x∈Q.cell,∃P∈C.active,x∈P.cell):
    Disjoint (Q.closedSquare k) (C.outerObstacle Q):=by
  apply Set.disjoint_left.mpr
  intro x hxQ hxG
  obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hxG
  obtain ⟨hp,hxP⟩:=Set.mem_iUnion.mp hP
  have h:=survivor_mutual_annulus C.annuli (C.no_ancestor hFine hQ) hx hp
  exact Set.disjoint_left.mp
    (actualDisk_disjoint_closed_expanded (C.small_radius P (survivors_subset _ _ _ hp)) h.2)
    hxQ hxP

theorem actual_annulus_deletion_eq
    (C:JWStoppingState N k O A)(hFine:∀P∈O,(P.level:ℕ)=N)
    {Q:JWGridSquare N}(hQ:C.allowedSquare Q)
    (hx:∃x∈Q.cell,∃P∈C.active,x∈P.cell):
    C.actualObstacle \ (Q.closedSquare k \ Q.closedSquare 0)=
      C.innerObstacle Q∪C.outerObstacle Q:=by
  have hd:=C.outerObstacle_disjoint_closed_annulus hFine hQ hx
  rw [C.innerObstacle_eq_compact_piece hFine hQ]
  ext x
  constructor
  · rintro ⟨hxOb,hxNoAnn⟩
    by_cases hInner:x∈Q.closedSquare 0
    · exact Or.inl ⟨hxOb,hInner⟩
    · right
      obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hxOb
      obtain ⟨hp,hxP⟩:=Set.mem_iUnion.mp hP
      have hNo:P∈survivors C.active Q k:=by
        apply Finset.mem_filter.mpr
        refine ⟨hp,?_⟩
        intro hh
        exact hxNoAnn ⟨expanded_subset_closed Q k
          (hh (actualDisk_subset_cell (C.small_radius P hp) hxP)),hInner⟩
      exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨hNo,hxP⟩⟩
  · rintro (⟨hxOb,hInner⟩|hxG)
    · exact ⟨hxOb,fun h=>h.2 hInner⟩
    · obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hxG
      obtain ⟨hp,hxP⟩:=Set.mem_iUnion.mp hP
      refine ⟨Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
        ⟨survivors_subset _ _ _ hp,hxP⟩⟩,?_⟩
      exact fun h=>Set.disjoint_left.mp hd h.1 hxG

theorem actual_replacement_obstacle_eq
    (C:JWStoppingState N k O A)(hFine:∀P∈O,(P.level:ℕ)=N)
    {Q:JWGridSquare N}(hQ:C.allowedSquare Q)
    (hx:∃x∈Q.cell,∃P∈C.active,x∈P.cell)
    {r:ℝ}(hr:0<r)(hrSmall:r<(Q.unitSide:ℝ)/2):
    (C.replace hFine Q hQ hx r hr hrSmall).actualObstacle=
      Q.actualDisk r∪C.outerObstacle Q:=by
  ext x
  constructor
  · intro hxOb
    obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hxOb
    obtain ⟨hp,hxP⟩:=Set.mem_iUnion.mp hP
    change P∈insert Q (survivors C.active Q k) at hp
    rcases Finset.mem_insert.mp hp with he|he
    · subst P
      change x∈Q.actualDisk (Function.update C.radius Q r Q) at hxP
      exact Or.inl (by simpa using hxP)
    · right
      have hne:P≠Q:=fun h=>survivor_not_selected C.active Q k (h ▸ he)
      exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
        ⟨he,(by simpa [replace,Function.update_of_ne hne] using hxP)⟩⟩
  · rintro (hxD|hxG)
    · exact Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr
        ⟨Finset.mem_insert_self _ _,(by simpa [replace] using hxD)⟩⟩
    · obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hxG
      obtain ⟨hp,hxP⟩:=Set.mem_iUnion.mp hP
      have hne:P≠Q:=fun h=>survivor_not_selected C.active Q k (h ▸ hp)
      exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
        ⟨Finset.mem_insert_of_mem hp,(by simpa [replace,Function.update_of_ne hne] using hxP)⟩⟩

end JWStoppingState
#print axioms JWGridSquare.actualDisk_strict_edges
#print axioms JWGridSquare.actualDisk_disjoint_closed_expanded
#print axioms JWGridSquare.outside_expanded_physical_far
#print axioms JWGridSquare.closed_square_physical_inside
#print axioms JWStoppingState.innerObstacle_eq_compact_piece
#print axioms JWStoppingState.outerObstacle_disjoint_closed_annulus
#print axioms JWStoppingState.actual_annulus_deletion_eq
#print axioms JWStoppingState.actual_replacement_obstacle_eq
end Caloric.Actual
