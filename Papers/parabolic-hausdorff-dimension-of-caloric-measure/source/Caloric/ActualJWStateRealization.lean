import Caloric.ActualJWGridInfinityDeletion
import Caloric.ActualJWStoppingMass
/-! Actual realizations of all finite stopping states by the genuine
harmonic measure at infinity. Active disks have genuine positive
radii; all mass is supported on their union, and the physical measure
has finite logarithmic energy. Deletion removes a disjoint compact
union of entire disks, not just a formal list of cells. Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

def actualStateLaw (C:JWStoppingState N k O A):Measure (Fin 2→ℝ):=
  gridInfinityLaw N C.actualObstacle

theorem active_actualDisk_subset (C:JWStoppingState N k O A)
    {P:JWGridSquare N}(hP:P∈C.active):
    P.actualDisk (C.radius P)⊆C.actualObstacle:=by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨hP,hx⟩⟩

theorem nonempty_state_inner (C:JWStoppingState N k O A)(h:C.active.Nonempty):
    HasGridInnerBall N C.actualObstacle:=by
  obtain ⟨P,hP⟩:=h
  exact actualDisk_gridInner P (C.positive_radius P hP) (C.active_actualDisk_subset hP)

theorem actualStateLaw_supported (C:JWStoppingState N k O A):
    C.actualStateLaw C.actualObstacleᶜ=0:=gridInfinityLaw_supported C.actualObstacle_compact

theorem actualStateLaw_probability (C:JWStoppingState N k O A)
    (h:C.active.Nonempty):IsProbabilityMeasure C.actualStateLaw:=
  gridInfinityLaw_probability C.actualObstacle_compact (C.nonempty_state_inner h)

theorem actualStateLaw_energy (C:JWStoppingState N k O A)(h:C.active.Nonempty):
    jwLogEnergy (Measure.map (physicalPoint N) C.actualStateLaw)≠∞:=
  gridInfinityLaw_physical_energy C.actualObstacle_compact (C.nonempty_state_inner h)

theorem heavyState_nonempty (C:JWStoppingState N k O A)
    {M:ℝ}(hM:0<M){Q:JWGridSquare N}(hQ:C.heavy C.actualStateLaw M Q):
    C.active.Nonempty:=by
  obtain ⟨x,hx,P,hP,hxP⟩:=C.heavy_occupancy C.actualStateLaw C.actualStateLaw_supported hM hQ
  exact ⟨P,hP⟩

/-- All active disks are strictly contained in their half-open
ownership cell, so a cell records exactly the mass of its own disk. -/
theorem obstacle_inter_active_cell (C:JWStoppingState N k O A)
    {P:JWGridSquare N}(hP:P∈C.active):
    C.actualObstacle∩P.cell=P.actualDisk (C.radius P):=by
  ext x
  constructor
  · rintro ⟨hxOb,hxP⟩
    obtain ⟨Q,hQ⟩:=Set.mem_iUnion.mp hxOb
    obtain ⟨hQa,hxQ⟩:=Set.mem_iUnion.mp hQ
    by_cases h:Q=P
    · simpa [h] using hxQ
    · have hD:=C.annuli Q hQa P hP h
      exact (Set.disjoint_left.mp hD
        (cell_subset_expanded Q k (actualDisk_subset_cell (C.small_radius Q hQa) hxQ)) hxP).elim
  · intro hx
    exact ⟨C.active_actualDisk_subset hP hx,actualDisk_subset_cell (C.small_radius P hP) hx⟩

theorem supported_measure_cell_eq (μ:Measure (Fin 2→ℝ))
    {S E F:Set (Fin 2→ℝ)}(hSupp:μ Sᶜ=0)
    (hE:MeasurableSet E)(hF:E∩S=F):μ E=μ F:=by
  have hR:μ.restrict S=μ:=Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hSupp)
  conv_lhs=>rw [←hR,Measure.restrict_apply hE,hF]

theorem actualStateLaw_disk_mass (C:JWStoppingState N k O A)
    {P:JWGridSquare N}(hP:P∈C.active):
    C.actualStateLaw P.cell=C.actualStateLaw (P.actualDisk (C.radius P)):=
  supported_measure_cell_eq C.actualStateLaw C.actualStateLaw_supported P.cell_measurable
    (by rw [inter_comm,C.obstacle_inter_active_cell hP])

theorem innerObstacle_subset_cell (C:JWStoppingState N k O A)(Q:JWGridSquare N):
    C.innerObstacle Q⊆Q.cell:=by
  intro x hx
  obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
  obtain ⟨hPs,hxP⟩:=Set.mem_iUnion.mp hP
  obtain ⟨hPa,hPC⟩:=Finset.mem_filter.mp hPs
  exact hPC (actualDisk_subset_cell (C.small_radius P hPa) hxP)

theorem innerObstacle_eq_cell_piece (C:JWStoppingState N k O A)
    (hFine:∀P∈O,(P.level:ℕ)=N)
    {Q:JWGridSquare N}(hQ:C.allowedSquare Q):
    Q.cell∩C.actualObstacle=C.innerObstacle Q:=by
  apply le_antisymm
  · rw [C.innerObstacle_eq_compact_piece hFine hQ]
    exact fun _ hx=>⟨hx.2,expanded_subset_closed Q 0 hx.1⟩
  · intro x hx
    refine ⟨C.innerObstacle_subset_cell Q hx,?_⟩
    rw [C.innerObstacle_eq_compact_piece hFine hQ] at hx
    exact hx.1

theorem innerObstacle_innerBall (C:JWStoppingState N k O A)
    (hFine:∀P∈O,(P.level:ℕ)=N)
    {Q:JWGridSquare N}(hQ:C.allowedSquare Q)
    (hx:∃x∈Q.cell,∃P∈C.active,x∈P.cell):
    HasGridInnerBall N (C.innerObstacle Q):=by
  obtain ⟨x,hxQ,P,hPa,hxP⟩:=hx
  have hPQ:P.cell⊆Q.cell:=by
    rcases cells_nested_or_disjoint P Q with h|h|h
    · exact h
    · exact (C.no_ancestor hFine hQ P hPa h).elim
    · exact (Set.disjoint_left.mp h hxP hxQ).elim
  apply actualDisk_gridInner P (C.positive_radius P hPa)
  intro y hy
  exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
    ⟨Finset.mem_filter.mpr ⟨hPa,hPQ⟩,hy⟩⟩

def deletedCells (C:JWStoppingState N k O A)(Q:JWGridSquare N):Finset (JWGridSquare N):=
  C.active.filter (fun P=>P.cell⊆Q.expanded k∧¬P.cell⊆Q.cell)

def deletedObstacle (C:JWStoppingState N k O A)(Q:JWGridSquare N):Set (Fin 2→ℝ):=
  obstacle (C.deletedCells Q) C.radius

theorem actualObstacle_partition (C:JWStoppingState N k O A)(Q:JWGridSquare N):
    C.actualObstacle=C.deletedObstacle Q∪(C.innerObstacle Q∪C.outerObstacle Q):=by
  ext x
  constructor
  · intro hx
    obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
    obtain ⟨hPa,hxP⟩:=Set.mem_iUnion.mp hP
    by_cases hInner:P.cell⊆Q.cell
    · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨hPa,hInner⟩,hxP⟩⟩))
    · by_cases hExp:P.cell⊆Q.expanded k
      · exact Or.inl (Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
          ⟨Finset.mem_filter.mpr ⟨hPa,hExp,hInner⟩,hxP⟩⟩)
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
          ⟨Finset.mem_filter.mpr ⟨hPa,hExp⟩,hxP⟩⟩))
  · rintro (hx|hx|hx)
    · obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
      obtain ⟨hPa,hxP⟩:=Set.mem_iUnion.mp hP
      exact C.active_actualDisk_subset (Finset.mem_filter.mp hPa).1 hxP
    · obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
      obtain ⟨hPa,hxP⟩:=Set.mem_iUnion.mp hP
      exact C.active_actualDisk_subset (Finset.mem_filter.mp hPa).1 hxP
    · obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
      obtain ⟨hPa,hxP⟩:=Set.mem_iUnion.mp hP
      exact C.active_actualDisk_subset (survivors_subset _ _ _ hPa) hxP

theorem obstacle_disjoint_of_cells (C:JWStoppingState N k O A)
    {S T:Finset (JWGridSquare N)}(hS:S⊆C.active)(hT:T⊆C.active)
    (hST:Disjoint S T):
    Disjoint (obstacle S C.radius) (obstacle T C.radius):=by
  apply Set.disjoint_left.mpr
  intro x hxS hxT
  obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hxS
  obtain ⟨hPS,hxP⟩:=Set.mem_iUnion.mp hP
  obtain ⟨Q,hQ⟩:=Set.mem_iUnion.mp hxT
  obtain ⟨hQT,hxQ⟩:=Set.mem_iUnion.mp hQ
  have hne:P≠Q:=fun h=>Finset.disjoint_left.mp hST hPS (h.symm ▸ hQT)
  exact Set.disjoint_left.mp (C.annuli P (hS hPS) Q (hT hQT) hne)
    (cell_subset_expanded P k (actualDisk_subset_cell (C.small_radius P (hS hPS)) hxP))
    (actualDisk_subset_cell (C.small_radius Q (hT hQT)) hxQ)

theorem deleted_disjoint_retained (C:JWStoppingState N k O A)(Q:JWGridSquare N):
    Disjoint (C.deletedObstacle Q) (C.innerObstacle Q∪C.outerObstacle Q):=by
  apply disjoint_union_right.mpr
  constructor
  · apply C.obstacle_disjoint_of_cells (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    apply Finset.disjoint_left.mpr
    intro P hP hPI
    exact (Finset.mem_filter.mp hP).2.2 (Finset.mem_filter.mp hPI).2
  · apply C.obstacle_disjoint_of_cells (Finset.filter_subset _ _) (survivors_subset _ _ _)
    apply Finset.disjoint_left.mpr
    intro P hP hPS
    exact (Finset.mem_filter.mp hPS).2 (Finset.mem_filter.mp hP).2.1

theorem actual_deletion_infinity_order (C:JWStoppingState N k O A)
    (hFine:∀P∈O,(P.level:ℕ)=N){Q:JWGridSquare N}(hQ:C.allowedSquare Q)
    (hx:∃x∈Q.cell,∃P∈C.active,x∈P.cell):
    (C.actualStateLaw.restrict (C.innerObstacle Q∪C.outerObstacle Q))≤
      gridInfinityLaw N (C.innerObstacle Q∪C.outerObstacle Q):=by
  unfold actualStateLaw
  rw [C.actualObstacle_partition Q]
  have hInner:=C.innerObstacle_innerBall hFine hQ hx
  obtain ⟨a,r,hr,hA⟩:=hInner
  exact gridInfinity_deletion_order (obstacle_isCompact _ _)
    ((obstacle_isCompact _ _).union (obstacle_isCompact _ _))
    (C.deleted_disjoint_retained Q) ⟨a,r,hr,hA.trans (image_mono subset_union_left)⟩

end JWStoppingState
#print axioms JWStoppingState.actualStateLaw_supported
#print axioms JWStoppingState.actualStateLaw_probability
#print axioms JWStoppingState.actualStateLaw_energy
#print axioms JWStoppingState.actualStateLaw_disk_mass
#print axioms JWStoppingState.actualObstacle_partition
#print axioms JWStoppingState.actual_deletion_infinity_order
end Caloric.Actual
