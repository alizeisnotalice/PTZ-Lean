import Caloric.JWTreeClopenMass
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
namespace Caloric.JWFrostman
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def clopenSets (D:ℕ):Set (Set (Paths D)):= {S|IsClopen S}
lemma clopenSets_ring (D:ℕ):IsSetRing (clopenSets D):=
  ⟨isClopen_empty,fun _ _ hs ht=>hs.union ht,fun _ _ hs ht=>hs.diff ht⟩
def flowContent {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):AddContent ℝ≥0∞ (clopenSets D):=
  IsSetRing.addContent_of_union (clopenWeight q K) (clopenSets_ring D)
    (clopenWeight_empty q K) (fun hE hF hDis=>clopenWeight_union q K hE hF hDis)
lemma flowContent_apply {D:ℕ}(q:ℝ≥0∞)(K E:Set (Paths D)):
    flowContent q K E=clopenWeight q K E:=rfl

lemma clopenSets_generate (D:ℕ):
    (inferInstance : MeasurableSpace (Paths D))=MeasurableSpace.generateFrom (clopenSets D):=by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α:=Paths D)]
    apply MeasurableSpace.generateFrom_le
    intro U hU
    rw [open_eq_coverSet U hU]
    unfold coverSet
    apply MeasurableSet.iUnion
    intro v
    apply MeasurableSet.iUnion
    intro hv
    exact MeasurableSpace.measurableSet_generateFrom (show nodeCylinder v∈clopenSets D from ⟨nodeCylinder_closed v,nodeCylinder_open v⟩)
  · apply MeasurableSpace.generateFrom_le
    intro U hU
    exact hU.1.measurableSet

lemma flowContent_sigmaSubadditive {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):
    (flowContent q K).IsSigmaSubadditive:=by
  intro f hf hUnion
  have hComp:IsCompact (⋃i,f i):=hUnion.1.isCompact
  have hCover:(⋃i,f i)⊆⋃i,f i:=le_rfl
  obtain ⟨V,hV⟩:=hComp.elim_finite_subcover f (fun i=>(hf i).2) hCover
  have hRev:(⋃i∈V,f i)⊆⋃i,f i:=by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,(mem_iUnion.mp hi).2⟩
  have he:(⋃i,f i)=⋃i∈V,f i:=subset_antisymm hV hRev
  rw [he]
  exact (addContent_biUnion_le (clopenSets_ring D) (m:=flowContent q K) (fun i hi=>hf i)).trans
    (ENNReal.sum_le_tsum V)

def treeFlowMeasure {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):Measure (Paths D):=
  (flowContent q K).measure (clopenSets_ring D).isSetSemiring (clopenSets_generate D).le
    (flowContent_sigmaSubadditive q K)
lemma treeFlowMeasure_cylinder {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):
    treeFlowMeasure q K (nodeCylinder v)=levelMass q K v.1 v.2:=by
  rw [treeFlowMeasure,AddContent.measure_eq _ _ (clopenSets_generate D) _ 
    (show nodeCylinder v∈clopenSets D from ⟨nodeCylinder_closed v,nodeCylinder_open v⟩),
    flowContent_apply,clopenWeight_cylinder]
lemma treeFlowMeasure_mass {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):
    treeFlowMeasure q K univ=capacity q K:=by
  rw [←rootCylinder D,treeFlowMeasure_cylinder]
  rfl
lemma treeFlowMeasure_finite {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):IsFiniteMeasure (treeFlowMeasure q K):=
  ⟨by rw [treeFlowMeasure_mass];exact (capacity_le_one q K).trans_lt (by norm_num)⟩
lemma treeFlowMeasure_cylinder_bound {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):
    treeFlowMeasure q K (nodeCylinder v)≤q^v.1:=
  (treeFlowMeasure_cylinder q K v).le.trans ((levelMass_le_cap q K _ _).trans (nodeCapacity_le_weight q K v))
lemma treeFlowMeasure_conull {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(hK:IsClosed K):
    treeFlowMeasure q K Kᶜ=0:=by
  let T:Set (Node D):={v|nodeCylinder v⊆Kᶜ}
  rw [open_eq_coverSet Kᶜ hK.isOpen_compl]
  unfold coverSet
  apply measure_iUnion_null
  intro v
  apply measure_iUnion_null
  intro hv
  rw [treeFlowMeasure_cylinder]
  apply levelMass_zero_if_empty
  exact Set.disjoint_left.mpr (fun x hxK hxC=>hv hxC hxK)

/-- A genuine countably additive measure from positive compact
capacity. The finite consistent flow is extended on the algebra
of actual clopen sets by Mathlib's additive-content measure
construction. It is not an assumed projective family. -/
theorem actual_compact_tree_frostman {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(hK:IsCompact K)
    (hCap:0<capacity q K):
    ∃ν:Measure (Paths D),IsProbabilityMeasure ν∧ν Kᶜ=0∧
      ∃C:ℝ≥0∞,C≠⊤∧∀v:Node D,ν (nodeCylinder v)≤C*q^v.1:=by
  let μ:=treeFlowMeasure q K
  let c:= (capacity q K)⁻¹
  let ν:=c•μ
  have hc:c≠⊤:=ENNReal.inv_ne_top.mpr hCap.ne'
  have hν:IsProbabilityMeasure ν:=⟨by
    unfold ν μ c
    rw [Measure.smul_apply,smul_eq_mul,treeFlowMeasure_mass,ENNReal.inv_mul_cancel hCap.ne' (capacity_finite q K)]⟩
  refine ⟨ν,hν,?_,c,hc,?_⟩
  · unfold ν μ
    rw [Measure.smul_apply,smul_eq_mul,treeFlowMeasure_conull q K hK.isClosed,mul_zero]
  · intro v
    unfold ν μ
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_right (treeFlowMeasure_cylinder_bound q K v) _

/-- Same explicit normalization as the compact tree theorem, retaining
the exact reciprocal capacity coefficient for quantitative content. -/
theorem actual_compact_tree_frostman_exact {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(hK:IsCompact K)
    (hCap:0<capacity q K):
    ∃ν:Measure (Paths D),IsProbabilityMeasure ν∧ν Kᶜ=0∧
      ∀v:Node D,ν (nodeCylinder v)≤(capacity q K)⁻¹*q^v.1:=by
  let μ:=treeFlowMeasure q K
  let c:= (capacity q K)⁻¹
  let ν:=c•μ
  have hν:IsProbabilityMeasure ν:=⟨by
    unfold ν μ c
    rw [Measure.smul_apply,smul_eq_mul,treeFlowMeasure_mass,ENNReal.inv_mul_cancel hCap.ne' (capacity_finite q K)]⟩
  refine ⟨ν,hν,?_,?_⟩
  · unfold ν μ
    rw [Measure.smul_apply,smul_eq_mul,treeFlowMeasure_conull q K hK.isClosed,mul_zero]
  · intro v
    unfold ν μ
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_right (treeFlowMeasure_cylinder_bound q K v) _
#print axioms treeFlowMeasure_cylinder
#print axioms treeFlowMeasure_conull
#print axioms actual_compact_tree_frostman_exact
end
end Caloric.JWFrostman
