import Directional.IndexedSurvival
namespace Directional
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume : Measure Phase) := ⟨by simp⟩

theorem phaseArc_frontier_subset (a b:ℝ):
    frontier (phaseArc a b)⊆{(a:Phase),(b:Phase)}:=by
  have hcl:closure (phaseArc a b)⊆((↑):ℝ→Phase) '' Icc a b:=
    closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).isClosed
  intro u hu
  rw [frontier,(phaseArc_open a b).interior_eq] at hu
  obtain ⟨t,ht,rfl⟩:=hcl hu.1
  by_cases ha:t=a
  · simp [ha]
  by_cases hb:t=b
  · simp [hb]
  exact False.elim (hu.2 ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm ha),lt_of_le_of_ne ht.2 hb⟩,rfl⟩)

theorem phase_singleton_null (u:Phase):volume {u}=0:=by
  let t:=(AddCircle.equivIoc (1:ℝ) 0 u)
  have ht:(t.val:Phase)=u:=(AddCircle.equivIoc (1:ℝ) 0).symm_apply_apply u
  rw [AddCircle.add_projection_respects_measure (T:=(1:ℝ)) 0 (measurableSet_singleton u)]
  have he:QuotientAddGroup.mk ⁻¹' ({u}:Set Phase)∩Ioc (0:ℝ) (0+1)={t.val}:=by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_singleton_iff]
    constructor
    · rintro ⟨hx,hI⟩
      exact phase_coe_inj_Ioc (by simpa using hI) (by simpa using t.property) (hx.trans ht.symm)
    · rintro rfl
      exact ⟨ht,t.property⟩
  rw [he,measure_singleton]

theorem phaseArc_frontier_null (a b:ℝ):volume (frontier (phaseArc a b))=0:=by
  apply measure_mono_null (phaseArc_frontier_subset a b)
  exact measure_union_null (phase_singleton_null (a:Phase)) (phase_singleton_null (b:Phase))

theorem edgeArc_frontier_null (e x:ℝ) (i:Bool):volume (frontier (edgeArc e x i))=0:=by
  cases i
  · exact phaseArc_frontier_null _ _
  · change volume (frontier ((fun u:Phase=>u-(x:Phase)) ⁻¹' phaseArc (1/2+e) (1-e)))=0
    apply measure_mono_null ((continuous_id.sub continuous_const).frontier_preimage_subset _)
    have hmp:MeasurePreserving (fun u:Phase=>u-(x:Phase)) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure Phase) (-(x:Phase))
    change volume ((fun u:Phase=>u-(x:Phase)) ⁻¹' frontier (phaseArc (1/2+e) (1-e)))=0
    rw [hmp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet,phaseArc_frontier_null]

def arcBoundary (e x:ℝ):Set Phase:=frontier (edgeArc e x false) ∪ frontier (edgeArc e x true)

theorem arcBoundary_null (e x:ℝ):volume (arcBoundary e x)=0 :=
  measure_union_null (edgeArc_frontier_null e x false) (edgeArc_frontier_null e x true)

def indexedBoundary (n:ℕ) (e x:ℝ):Set (IndexedPhase n):=
  ⋃ v:NodeIndex n, (fun U=>U v) ⁻¹' arcBoundary e x

lemma indexedBoundary_mem {n:ℕ} {e x:ℝ} {U:IndexedPhase n}:
    U∈indexedBoundary n e x↔∃ v:NodeIndex n,U v∈arcBoundary e x:=by
  simp [indexedBoundary]

theorem indexed_accessible_frontier (n:ℕ) (e x:ℝ):
    frontier (indexedAccessible n e x)⊆indexedBoundary n e x:=by
  induction n with
  |zero=>rw [indexedAccessible_zero,frontier_univ];exact empty_subset _
  |succ n ih=>
    let A:Set (IndexedPhase (n+1)) := (fun U=>U none) ⁻¹' edgeArc e x false
    let B:Set (IndexedPhase (n+1)) := (fun U=>U none) ⁻¹' edgeArc e x true
    let L:IndexedPhase (n+1)→IndexedPhase n:=fun U i=>U (some (Sum.inl i))
    let R:IndexedPhase (n+1)→IndexedPhase n:=fun U i=>U (some (Sum.inr i))
    let C:=L ⁻¹' indexedAccessible n e x
    let D:=R ⁻¹' indexedAccessible n e x
    have hA:frontier A⊆indexedBoundary (n+1) e x:=by
      intro U hU
      have H:U none∈frontier (edgeArc e x false):=
        (continuous_apply none).frontier_preimage_subset _ hU
      exact indexedBoundary_mem.mpr ⟨none,Or.inl H⟩
    have hB:frontier B⊆indexedBoundary (n+1) e x:=by
      intro U hU
      have H:U none∈frontier (edgeArc e x true):=
        (continuous_apply none).frontier_preimage_subset _ hU
      exact indexedBoundary_mem.mpr ⟨none,Or.inr H⟩
    have hC:frontier C⊆indexedBoundary (n+1) e x:=by
      intro U hU
      have hL:Continuous L:=continuous_pi (fun _=>continuous_apply _)
      have H:L U∈frontier (indexedAccessible n e x):=hL.frontier_preimage_subset _ hU
      obtain ⟨i,hi⟩:=indexedBoundary_mem.mp (ih H)
      exact indexedBoundary_mem.mpr ⟨some (Sum.inl i),hi⟩
    have hD:frontier D⊆indexedBoundary (n+1) e x:=by
      intro U hU
      have hR:Continuous R:=continuous_pi (fun _=>continuous_apply _)
      have H:R U∈frontier (indexedAccessible n e x):=hR.frontier_preimage_subset _ hU
      obtain ⟨i,hi⟩:=indexedBoundary_mem.mp (ih H)
      exact indexedBoundary_mem.mpr ⟨some (Sum.inr i),hi⟩
    rw [indexedAccessible_succ]
    change frontier ((A∩C)∪(B∩D))⊆_
    exact (frontier_union_subset _ _).trans (union_subset
      (inter_subset_left.trans ((frontier_inter_subset _ _).trans
        (union_subset (inter_subset_left.trans hA) (inter_subset_right.trans hC))))
      (inter_subset_right.trans ((frontier_inter_subset _ _).trans
        (union_subset (inter_subset_left.trans hB) (inter_subset_right.trans hD)))))

lemma indexed_eval_null {n:ℕ} (v:NodeIndex n) {A:Set Phase} (hA:volume A=0):
    indexedHaar n ((fun U=>U v) ⁻¹' A)=0:=by
  classical
  have he:(fun U:IndexedPhase n=>U v) ⁻¹' A=Set.pi univ (fun j=>if j=v then A else univ):=by
    ext U
    simp only [mem_preimage,mem_pi,mem_univ,forall_true_left]
    constructor
    · intro h j; by_cases hj:j=v <;> simp [hj,h]
    · intro h; simpa using h v
  rw [he,indexedHaar,Measure.pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  simp [hA]

theorem indexed_accessible_null_frontier (n:ℕ) (e x:ℝ):
    indexedHaar n (frontier (indexedAccessible n e x))=0:=by
  apply measure_mono_null (indexed_accessible_frontier n e x)
  exact measure_iUnion_null (fun v=>indexed_eval_null v (arcBoundary_null e x))

end
end Directional
