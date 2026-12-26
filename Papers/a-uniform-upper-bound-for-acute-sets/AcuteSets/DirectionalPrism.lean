import AcuteSets.ChordTransport

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped Pointwise ENNReal InnerProductSpace BigOperators
variable {n m : ℕ}

/-- Exact first exit from a compact convex finite-halfspace body along
the backward ray x−rv. An attaining normal has strictly negative dot
product with v, and the true intersection point lies in its closed face. -/
theorem backward_exit_facet (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (v : Point (n+1)) {x : Point (n+1)} {t : ℝ}
    (ht : 0≤t) (hx : x∈halfspaceBody N b) (hout : x-t • v∉halfspaceBody N b) :
    ∃ i : Fin (m+1),∃ r : ℝ, 0< -⟪N i,v⟫_ℝ ∧ 0≤r ∧ r<t ∧
      x-r • v∈halfspaceBody N b ∧ ⟪N i,x-r • v⟫_ℝ=b i := by
  let k := fun i=> -⟪N i,v⟫_ℝ
  have hbad : ∃ i, b i<⟪N i,x-t • v⟫_ℝ := by
    by_contra! h
    exact hout h
  obtain ⟨j,hj⟩ := hbad
  have hj' : slack N b j x<t*k j := by
    unfold slack k
    rw [inner_sub_right,real_inner_smul_right] at hj
    linarith
  have hj0 : 0≤slack N b j x := sub_nonneg.mpr (hx j)
  let P := Finset.univ.filter fun i=>0<k i
  have hjk : 0<k j := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos ht h
    linarith
  have hjP : j∈P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjk⟩
  have hP : P.Nonempty := ⟨j,hjP⟩
  let r := P.inf' hP (fun i=>slack N b i x/k i)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hP (fun i=>slack N b i x/k i)
  have hik : 0<k i := (Finset.mem_filter.mp hi).2
  have hr0 : 0≤r := by rw [show r=slack N b i x/k i from he];exact div_nonneg (sub_nonneg.mpr (hx i)) hik.le
  have hrt : r<t := (Finset.inf'_le (fun i=>slack N b i x/k i) hjP).trans_lt ((div_lt_iff₀ hjk).mpr hj')
  have hrik : r*k i=slack N b i x := by rw [show r=slack N b i x/k i from he,div_mul_cancel₀ _ hik.ne']
  refine ⟨i,r,hik,hr0,hrt,?_,?_⟩
  · intro l
    change ⟪N l,x-r • v⟫_ℝ≤b l
    rw [inner_sub_right,real_inner_smul_right]
    have hx' := hx l
    by_cases hk : 0<k l
    · have hm : l∈P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
      have hh := (le_div_iff₀ hk).mp (Finset.inf'_le (fun i=>slack N b i x/k i) hm)
      change r*(-⟪N l,v⟫_ℝ)≤b l-⟪N l,x⟫_ℝ at hh
      linarith
    · have hh := mul_nonpos_of_nonneg_of_nonpos hr0 (le_of_not_gt hk)
      change r*(-⟪N l,v⟫_ℝ)≤0 at hh
      linarith
  · rw [inner_sub_right,real_inner_smul_right]
    change r*(-⟪N i,v⟫_ℝ)=b i-⟪N i,x⟫_ℝ at hrik
    linarith

/-- Closed-facet oblique prism (only inward-facing normals are used
in the directional loss cover). -/
def entryPrism (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (v : Point (n+1)) (t : ℝ) (i : Fin (m+1)) :=
  if 0< -⟪N i,v⟫_ℝ then
    (halfspaceBody N b∩{y | ⟪N i,y⟫_ℝ=b i})+((fun r : ℝ=>r • v) '' Icc 0 t)
  else ∅

theorem entryPrism_compact (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (v : Point (n+1))
    (hC : IsCompact (halfspaceBody N b)) (t : ℝ) (i : Fin (m+1)) :
    IsCompact (entryPrism N b v t i) := by
  unfold entryPrism
  split
  · exact (hC.inter_right (isClosed_eq (continuous_const.inner continuous_id) continuous_const)).add
      (isCompact_Icc.image (continuous_id.smul continuous_const))
  · exact isCompact_empty

theorem directionalLoss_cover (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (v : Point (n+1))
    {t : ℝ} (ht : 0≤t) :
    halfspaceBody N b\shiftedBody (halfspaceBody N b) v t⊆⋃ i,entryPrism N b v t i := by
  rintro x ⟨hx,hout⟩
  have hnot : x-t • v∉halfspaceBody N b := by
    intro hh
    apply hout
    exact ⟨t • v,mem_singleton _,x-t • v,hh,by change t • v+(x-t • v)=x;module⟩
  obtain ⟨i,r,hi,hr,hrt,hy,hplane⟩ := backward_exit_facet N b v ht hx hnot
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  rw [entryPrism,if_pos hi]
  exact ⟨x-r • v,⟨hy,hplane⟩,r • v,⟨r,⟨hr,hrt.le⟩,rfl⟩,by change x-r • v+r • v=x;module⟩

end AcuteSets
