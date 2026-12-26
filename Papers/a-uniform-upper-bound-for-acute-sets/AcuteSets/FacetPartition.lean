import AcuteSets.ActualFacetRepresentation
import AcuteSets.ErosionLogconcavity

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {d m : ℕ}

def nearestRegion (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ) (i : Fin (m+1)) : Set (Point d) :=
  {x | x∈halfspaceBody N b ∧ ∀ j, j≠i → slack N b i x<slack N b j x}

def allTies (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ) : Set (Point d) :=
  ⋃ i : Fin (m+1), ⋃ j : Fin (m+1), ⋃ _ : i≠j, {x | slack N b i x=slack N b j x}

theorem allTies_null (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ)
    (hpair : Function.Injective (fun i => (N i,b i))) : volume (allTies N b)=0 := by
  unfold allTies
  apply measure_iUnion_null; intro i
  apply measure_iUnion_null; intro j
  apply measure_iUnion_null; intro hij
  exact tie_null N b (fun h=>hij (hpair h))

theorem nearestRegion_subset (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    nearestRegion N b i⊆halfspaceBody N b := fun _ h=>h.1

theorem nearestRegion_measurable (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ)
    (hC : MeasurableSet (halfspaceBody N b)) (i : Fin (m+1)) : MeasurableSet (nearestRegion N b i) := by
  have hc : ∀ j, Continuous (slack N b j) := fun j =>
    continuous_const.sub (continuous_const.inner continuous_id)
  have he : nearestRegion N b i=halfspaceBody N b∩(⋂ j, ⋂ _ : j≠i, {x | slack N b i x<slack N b j x}) := by
    ext x; simp [nearestRegion]
  rw [he]
  exact hC.inter (MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>(isOpen_lt (hc i) (hc j)).measurableSet)

theorem nearestRegion_pairwise (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ) :
    Pairwise (fun i j => Disjoint (nearestRegion N b i) (nearestRegion N b j)) := by
  intro i j hij
  change Disjoint (nearestRegion N b i) (nearestRegion N b j)
  rw [Set.disjoint_left]
  intro x hi hj
  exact (not_lt_of_ge (hj.2 i hij).le) (hi.2 j hij.symm)

/-- The actual finite nearest-facet partition covers the body except for
null ties; no regularity or distributed radius law is assumed. -/
theorem nearestRegion_cover_ae (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ)
    (hpair : Function.Injective (fun i => (N i,b i))) :
    (⋃ i, nearestRegion N b i) =ᵐ[(volume : Measure (Point d))] halfspaceBody N b := by
  classical
  apply ae_eq_set.mpr
  constructor
  · have hs : (⋃ i, nearestRegion N b i)⊆halfspaceBody N b := iUnion_subset fun i => nearestRegion_subset N b i
    rw [diff_eq_empty.mpr hs,measure_empty]
  · apply measure_mono_null _ (allTies_null N b hpair)
    intro x hx
    by_contra hnot
    obtain ⟨i,hi⟩ := minSlack_attained N b x
    have hstrict (j : Fin (m+1)) (hj : j≠i) : slack N b i x < slack N b j x := by
      have hh := minSlack_le N b x j
      rw [hi] at hh
      apply lt_of_le_of_ne hh
      intro he
      exact hnot (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj.symm,he⟩⟩⟩)
    exact hx.2 (mem_iUnion.mpr ⟨i,hx.1,hstrict⟩)

/-- Genuine finite measure decomposition of the inner parallel body into
its mutually disjoint nearest-facet regions. This is the global finite
partition part of the interior volume disintegration. -/
theorem erosion_nearest_partition_volume (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ)
    (hpair : Function.Injective (fun i => (N i,b i))) (hC : IsCompact (halfspaceBody N b))
    {v : ℝ} (hv : 0≤v) :
    volume.real (erodedBody N b v)=∑ i, volume.real (erodedBody N b v∩nearestRegion N b i) := by
  let D := erodedBody N b v
  have hD := erodedBody_compact hC hv
  have hsub : D⊆halfspaceBody N b := fun x hx i => (hx i).trans (sub_le_self _ hv)
  have hAE := ae_eq_set_inter (ae_eq_refl D) (nearestRegion_cover_ae N b hpair)
  rw [inter_iUnion,inter_eq_left.mpr hsub] at hAE
  rw [←measureReal_congr hAE]
  apply measureReal_iUnion_fintype
  · intro i j hij
    exact Disjoint.mono inter_subset_right inter_subset_right (nearestRegion_pairwise N b hij)
  · intro i
    exact hD.measurableSet.inter (nearestRegion_measurable N b hC.measurableSet i)
  · intro i
    exact measure_ne_top_of_subset inter_subset_left hD.measure_ne_top

end AcuteSets
