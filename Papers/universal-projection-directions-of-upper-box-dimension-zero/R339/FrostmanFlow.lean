import R339.FrostmanAnalyticCompact
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def nodeCapacity {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):ℝ≥0∞:=capacity q (K∩nodeCylinder v)
def childNode {D:ℕ}(v:Node D)(i:Word D):Node D:=⟨v.1+1,Fin.snoc v.2 i⟩
lemma childNode_ancestor {D:ℕ}(v:Node D)(i:Word D):Ancestor v (childNode v i):=by
  refine ⟨Nat.le_succ _,?_⟩
  intro j
  change v.2 j=(@Fin.snoc v.1 (fun _=>Word D) v.2 i) j.castSucc
  simp
lemma childNode_cylinder_union {D:ℕ}(v:Node D):
    nodeCylinder v=⋃i:Word D,nodeCylinder (childNode v i):=by
  ext ω
  constructor
  · intro h
    refine mem_iUnion.mpr ⟨ω v.1,?_⟩
    intro j
    refine Fin.lastCases ?_ (fun k=>?_) j
    · simp [childNode]
    · simpa only [childNode,Fin.coe_castSucc,Fin.snoc_castSucc] using h k
  · intro h
    obtain ⟨i,hi⟩:=mem_iUnion.mp h
    exact ancestor_subset (childNode_ancestor v i) hi
lemma nodeCapacity_le_weight {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):
    nodeCapacity q K v≤ q^v.1:=by
  have H:K∩nodeCylinder v⊆coverSet ({v}:Set (Node D)):=by
    intro ω hω
    exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨rfl,hω.2⟩⟩
  exact (capacity_le_coverCost q H).trans_eq (coverCost_singleton q v)
lemma nodeCapacity_finite {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):nodeCapacity q K v≠⊤:=
  capacity_finite q _
lemma capacity_union_le {D:ℕ}(q:ℝ≥0∞)(A B:Set (Paths D)):
    capacity q (A∪B)≤capacity q A+capacity q B:=
  le_trans le_self_add (capacity_strong_subadditive q A B)
lemma capacity_finset_union_le {D:ℕ}{ι:Type*}(q:ℝ≥0∞)(V:Finset ι)(S:ι→Set (Paths D)):
    capacity q (⋃i∈V,S i)≤∑i∈V,capacity q (S i):=by
  classical
  induction V using Finset.induction_on with
  | empty => simp [capacity_empty]
  | @insert i V hi ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert hi]
    exact (capacity_union_le _ _ _).trans (add_le_add_left ih _)
lemma nodeCapacity_child_sum {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):
    nodeCapacity q K v≤∑i:Word D,nodeCapacity q K (childNode v i):=by
  unfold nodeCapacity
  rw [childNode_cylinder_union,Set.inter_iUnion]
  simpa only [Finset.mem_univ,Set.iUnion_true] using
    capacity_finset_union_le q (Finset.univ:Finset (Word D)) (fun i=>K∩nodeCylinder (childNode v i))
def childCapacitySum {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):ℝ≥0∞:=
    ∑i:Word D,nodeCapacity q K (childNode v i)
lemma childCapacitySum_finite {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(v:Node D):childCapacitySum q K v≠⊤:=
    ENNReal.sum_ne_top.mpr (fun i _=>nodeCapacity_finite q K (childNode v i))

def levelMass {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):∀n:ℕ,(Fin n→Word D)→ℝ≥0∞
  | 0,_=>capacity q K
  | n+1,w=>
    let v:Node D:=⟨n,Fin.init w⟩
    levelMass q K n v.2*(nodeCapacity q K ⟨n+1,w⟩/childCapacitySum q K v)

lemma levelMass_snoc {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(n:ℕ)(w:Fin n→Word D)(i:Word D):
    levelMass q K (n+1) (Fin.snoc w i)=levelMass q K n w*
      (nodeCapacity q K (childNode ⟨n,w⟩ i)/childCapacitySum q K ⟨n,w⟩):=by
  simp [levelMass,childNode,Fin.init_snoc]
lemma levelMass_le_cap {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D)):
    ∀n (w:Fin n→Word D),levelMass q K n w≤ nodeCapacity q K ⟨n,w⟩:=by
  intro n
  induction n with
  | zero =>
    intro w
    have he:(⟨0,w⟩:Node D)=rootNode D:=by congr 1;exact Subsingleton.elim _ _
    rw [he,nodeCapacity,rootCylinder,inter_univ]
    exact le_rfl
  | succ n ih =>
    intro w
    let v:Node D:=⟨n,Fin.init w⟩
    let S:=childCapacitySum q K v
    have hM:levelMass q K n v.2≤ S:=(ih _).trans (nodeCapacity_child_sum q K v)
    have hS: S≠⊤:=childCapacitySum_finite q K v
    change levelMass q K n v.2*(nodeCapacity q K ⟨n+1,w⟩/S)≤_
    by_cases hzero:S=0
    · have hM0:levelMass q K n v.2=0:=le_antisymm (hM.trans_eq hzero) (zero_le _)
      simp [hM0]
    · exact (mul_le_mul_right' hM _).trans_eq (ENNReal.mul_div_cancel hzero hS)
lemma levelMass_child_sum {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(n:ℕ)(w:Fin n→Word D):
    (∑i:Word D,levelMass q K (n+1) (Fin.snoc w i))=levelMass q K n w:=by
  let v:Node D:=⟨n,w⟩
  let S:=childCapacitySum q K v
  have hS:S≠⊤:=childCapacitySum_finite q K v
  have hM:levelMass q K n w≤ S:=(levelMass_le_cap q K n w).trans (nodeCapacity_child_sum q K v)
  simp_rw [levelMass_snoc]
  rw [←Finset.mul_sum]
  by_cases h0:S=0
  · have hM0:=le_antisymm (hM.trans_eq h0) (zero_le _)
    simp [hM0]
  · simp_rw [div_eq_mul_inv]
    rw [←Finset.sum_mul]
    change levelMass q K n w*(S*S⁻¹)=levelMass q K n w
    rw [ENNReal.mul_inv_cancel h0 hS,mul_one]
lemma levelMass_zero_if_empty {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(n:ℕ)(w:Fin n→Word D)
    (h:Disjoint K (nodeCylinder ⟨n,w⟩)):levelMass q K n w=0:=by
  apply le_antisymm (le_trans (levelMass_le_cap q K n w) _) (zero_le _)
  unfold nodeCapacity
  rw [Set.disjoint_iff_inter_eq_empty.mp h,capacity_empty]

def initLastEquiv {D:ℕ}(n:ℕ): (Fin (n+1)→Word D) ≃ (Fin n→Word D)×Word D where
  toFun w:=(Fin.init w,w (Fin.last n))
  invFun p:=Fin.snoc p.1 p.2
  left_inv:=Fin.snoc_init_self
  right_inv:=fun p=>by simp
lemma levelMass_total {D:ℕ}(q:ℝ≥0∞)(K:Set (Paths D))(n:ℕ):
    (∑w:Fin n→Word D,levelMass q K n w)=capacity q K:=by
  induction n with
  | zero =>
    change (∑w:Fin 0→Word D,capacity q K)=capacity q K
    simp
  | succ n ih =>
    have H:(∑w:Fin (n+1)→Word D,levelMass q K (n+1) w)=
      ∑p:(Fin n→Word D)×Word D,levelMass q K (n+1) (Fin.snoc p.1 p.2):=by
      apply Fintype.sum_equiv (initLastEquiv n)
      intro x
      simp [initLastEquiv,Fin.snoc_init_self]
    rw [H,Fintype.sum_prod_type]
    simp_rw [levelMass_child_sum]
    exact ih
end
end R339.Frostman
