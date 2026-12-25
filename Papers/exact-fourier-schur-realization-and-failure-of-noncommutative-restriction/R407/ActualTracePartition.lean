import R407.ActualLocalGeneralCompression
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

def localCellUnion (S T:localizedE d):localizedE d:=
  ⟨S.val∪T.val,S.property.1.union T.property.1,
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨S.property.2,T.property.2⟩)⟩

lemma localBasis_union_disjoint (S T:localizedE d)(hST:Disjoint S.val T.val)(t:Γ):
    orbitLocalBasis D hD (localCellUnion S T).val (localCellUnion S T).property.1 (localCellUnion S T).property.2 t=
      orbitLocalBasis D hD S.val S.property.1 S.property.2 t+
      orbitLocalBasis D hD T.val T.property.1 T.property.2 t := by
  apply Lp.ext
  filter_upwards [orbitLocalBasis_ae D hD (localCellUnion S T).val (localCellUnion S T).property.1 (localCellUnion S T).property.2 t,
    orbitLocalBasis_ae D hD S.val S.property.1 S.property.2 t,
    orbitLocalBasis_ae D hD T.val T.property.1 T.property.2 t,
    Lp.coeFn_add (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)
      (orbitLocalBasis D hD T.val T.property.1 T.property.2 t)] with p h1 h2 h3 h4
  rw [h1,h4]
  change _=orbitLocalBasis D hD S.val S.property.1 S.property.2 t p+orbitLocalBasis D hD T.val T.property.1 T.property.2 t p
  rw [h2,h3]
  by_cases hS:p.1.1.val∈S.val <;> by_cases hT:p.1.1.val∈T.val <;>
    by_cases ht:p.1.2=t <;> by_cases hr:p.2=1 <;>
      simp [localizedBasisSet,localCellUnion,hS,hT,ht,hr]
  all_goals exact False.elim (Set.disjoint_left.mp hST hS hT)

lemma localBasis_empty (hE:MeasurableSet (∅:Set (RealMat d)))(hEf:volume (∅:Set (RealMat d))<∞)(t:Γ):
    orbitLocalBasis D hD ∅ hE hEf t=0 := by
  apply Lp.ext
  filter_upwards [orbitLocalBasis_ae D hD ∅ hE hEf t,Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with p h1 h2
  rw [h1]
  simp only [localizedBasisSet,preimage_empty,empty_prod,indicator_empty',Pi.zero_apply]
  exact h2.symm

lemma localBasis_cross_zero (Y:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (S T:localizedE d)(hST:Disjoint S.val T.val)(t s:Γ):
    ⟪orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
      Y (orbitLocalBasis D hD T.val T.property.1 T.property.2 s)⟫_ℂ=0 := by
  let P:=xProjection (Γ:=Γ) D S.val S.property.1
  let v:=orbitLocalBasis D hD S.val S.property.1 S.property.2 t
  let w:=orbitLocalBasis D hD T.val T.property.1 T.property.2 s
  have hv:P v=v:=by
    change xProjection D S.val S.property.1 (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)=_
    rw [xProjection_localBasis];simp only [inter_self];rfl
  have hw:P w=0:=by
    change xProjection D S.val S.property.1 (orbitLocalBasis D hD T.val T.property.1 T.property.2 s)=_
    rw [xProjection_localBasis]
    have he:T.val∩S.val=∅:=Set.disjoint_iff_inter_eq_empty.mp hST.symm
    simp only [he,localBasis_empty]
  have hP:=xProjection_selfAdjoint (Γ:=Γ) D S.val S.property.1
  change IsSelfAdjoint P at hP
  have hC:P (Y w)=Y (P w):=congrArg (fun A:OrbitOp (Γ:=Γ) D=>A w) (xProjection_commutes_VN D hD Y hY S.val S.property.1)
  change ⟪v,Y w⟫_ℂ=0
  calc
    ⟪v,Y w⟫_ℂ=⟪P v,Y w⟫_ℂ:=by rw [hv]
    _=⟪v,P (Y w)⟫_ℂ:=by
      have h:=ContinuousLinearMap.adjoint_inner_left P (Y w) v
      change ⟪star P v,Y w⟫_ℂ=_ at h
      simpa only [hP.star_eq] using h
    _=0:=by rw [hC,hw,map_zero,inner_zero_right]

/-- Local trace is exactly additive across disjoint physical cells; the
commutation property is that of the actual genuine spatial VN. -/
lemma localTraceSum_disjoint_union (Y:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(hpos:0≤Y)
    (S T:localizedE d)(hST:Disjoint S.val T.val)(F:Finset Γ):
    localTraceSum D hD Y (localCellUnion S T) F=
      localTraceSum D hD Y S F+localTraceSum D hD Y T F := by
  unfold localTraceSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [localBasis_union_disjoint D hD S T hST t,map_add,inner_add_right,inner_add_left,inner_add_left,
    localBasis_cross_zero D hD Y hY S T hST t t,localBasis_cross_zero D hD Y hY T S hST.symm t t,
    add_zero,zero_add,Complex.add_re,ENNReal.ofReal_add (actual_positive_quad Y hpos _) (actual_positive_quad Y hpos _)]

def localCellFinUnion {K:Type*}(J:Finset K)(S:K→localizedE d):localizedE d :=
  ⟨⋃k∈J,(S k).val,Finset.measurableSet_biUnion J (fun k hk=>(S k).property.1),
    (measure_biUnion_finset_le J (fun k=>(S k).val)).trans_lt
      (ENNReal.sum_lt_top.mpr (fun k _=>(S k).property.2))⟩

theorem localTraceSum_partition {K:Type*}(J:Finset K)(S:K→localizedE d)
    (hS:Pairwise (fun a b=>Disjoint (S a).val (S b).val))
    (Y:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(hY0:0≤Y)(F:Finset Γ):
    ∑k∈J,localTraceSum D hD Y (S k) F=
      localTraceSum D hD Y (localCellFinUnion J S) F := by
  classical
  induction J using Finset.induction_on with
  | empty=>
    rw [Finset.sum_empty]
    have he:localCellFinUnion (∅:Finset K) S=⟨∅,MeasurableSet.empty,by simp⟩:=by
      apply Subtype.ext
      simp [localCellFinUnion]
    rw [he]
    unfold localTraceSum
    simp [localBasis_empty,map_zero]
  | insert k J hk ih=>
    have hd:Disjoint (S k).val (localCellFinUnion J S).val:=by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨j,hj,hxj⟩:=Set.mem_iUnion₂.mp hx'
      exact Set.disjoint_left.mp (hS (show k≠j from fun h=>hk (h.symm▸hj))) hx hxj
    have he:localCellFinUnion (insert k J) S=localCellUnion (S k) (localCellFinUnion J S):=by
      apply Subtype.ext
      simp [localCellFinUnion,localCellUnion]
    rw [Finset.sum_insert hk,ih,he,localTraceSum_disjoint_union D hD Y hY hY0 _ _ hd F]

theorem localTraceSum_partition_le {K:Type*}(J:Finset K)(S:K→localizedE d)
    (hS:Pairwise (fun a b=>Disjoint (S a).val (S b).val))
    (Y:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(hY0:0≤Y)(F:Finset Γ):
    ∑k∈J,localTraceSum D hD Y (S k) F≤localizedTraceWeight D hD Y := by
  rw [localTraceSum_partition D hD J S hS Y hY hY0 F]
  rw [localizedTraceWeight_eq]
  exact le_iSup_of_le (localCellFinUnion J S) (le_iSup (localTraceSum D hD Y (localCellFinUnion J S)) F)
end
end R407
