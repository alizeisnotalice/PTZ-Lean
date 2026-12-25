import R407.ActualTraceSimpleDensity
import R407.ActualSchattenReceiver
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

abbrev CoreSimpleFn := SimpleFunc D (Γ×Γ→₀ℂ)

def simpleCoeffLabels (q:CoreSimpleFn (Γ:=Γ) D):Finset (Γ×Γ):=q.range.biUnion Finsupp.support
lemma simpleCoeffLabels_mem (q:CoreSimpleFn (Γ:=Γ) D)(x:D)(z:Γ×Γ)(hz:q x z≠0):
    z∈simpleCoeffLabels D q:=Finset.mem_biUnion.mpr ⟨q x,SimpleFunc.mem_range_self q x,Finsupp.mem_support_iff.mpr hz⟩

def simpleCoeffBound (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):ℝ:=∑ a∈q.range,‖a z‖
lemma simpleCoeffBound_nonneg (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):0≤simpleCoeffBound D q z:=
  Finset.sum_nonneg (fun _ _=>norm_nonneg _)
lemma simpleCoeffBound_valid (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ)(x:D):‖q x z‖≤simpleCoeffBound D q z:=
  Finset.single_le_sum (fun a _=>norm_nonneg (a z)) (SimpleFunc.mem_range_self q x)

def simpleCoeffUnit (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):OrbitOp (Γ:=Γ) D :=
  orbitMatrixUnit D hD (fun x=>q x z) (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using (q.map (fun a:Γ×Γ→₀ℂ=>a z)).measurable)
    (simpleCoeffBound_nonneg D q z) (simpleCoeffBound_valid D q z) z.1 z.2

lemma simpleCoeffUnit_ae (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ)(f:orbitHilbert (Γ:=Γ) D):
    (simpleCoeffUnit D hD q z f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure D]
      fun x=>if x.1.2=z.1 then q x.1.1 z*f ((x.1.1,z.2),x.2) else 0 :=
  orbitMatrixUnit_ae D hD (fun x=>q x z) (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using (q.map (fun a:Γ×Γ→₀ℂ=>a z)).measurable) _ _ z.1 z.2 f

lemma simpleCoeffUnit_zero (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ)(h:∀x,q x z=0):
    simpleCoeffUnit D hD q z=0:=by
  ext f
  filter_upwards [simpleCoeffUnit_ae D hD q z f,Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with x h1 h2
  change simpleCoeffUnit D hD q z f x=(0:orbitHilbert (Γ:=Γ) D) x
  rw [h1,h2,h]
  split <;> simp

lemma simpleCoeffUnit_add (q r:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):
    simpleCoeffUnit D hD (q+r) z=simpleCoeffUnit D hD q z+simpleCoeffUnit D hD r z :=by
  ext f
  filter_upwards [simpleCoeffUnit_ae D hD (q+r) z f,simpleCoeffUnit_ae D hD q z f,simpleCoeffUnit_ae D hD r z f,
    Lp.coeFn_add (simpleCoeffUnit D hD q z f) (simpleCoeffUnit D hD r z f)] with x h0 h1 h2 h3
  change simpleCoeffUnit D hD (q+r) z f x=(simpleCoeffUnit D hD q z f+simpleCoeffUnit D hD r z f) x
  rw [h0,h3]
  change _=simpleCoeffUnit D hD q z f x+simpleCoeffUnit D hD r z f x
  rw [h1,h2]
  by_cases h:x.1.2=z.1
  · simp only [if_pos h,SimpleFunc.add_apply,Finsupp.add_apply,add_mul]
  · simp [h]

lemma simpleCoeffUnit_smul (c:ℂ)(q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):
    simpleCoeffUnit D hD (c•q) z=c•simpleCoeffUnit D hD q z :=by
  ext f
  filter_upwards [simpleCoeffUnit_ae D hD (c•q) z f,simpleCoeffUnit_ae D hD q z f,
    Lp.coeFn_smul c (simpleCoeffUnit D hD q z f)] with x h0 h1 h2
  change simpleCoeffUnit D hD (c•q) z f x=(c•simpleCoeffUnit D hD q z f) x
  rw [h0,h2]
  change _=c•simpleCoeffUnit D hD q z f x
  rw [h1]
  by_cases h:x.1.2=z.1
  · simp only [if_pos h,SimpleFunc.smul_apply,Finsupp.smul_apply,smul_eq_mul,mul_assoc]
  · simp [h]

def coreSimpleOp (q:CoreSimpleFn (Γ:=Γ) D):OrbitOp (Γ:=Γ) D:=
  ∑ z∈simpleCoeffLabels D q,simpleCoeffUnit D hD q z

lemma coreSimpleOp_sum_on (q:CoreSimpleFn (Γ:=Γ) D)(Z:Finset (Γ×Γ))(hZ:simpleCoeffLabels D q⊆Z):
    coreSimpleOp D hD q=∑ z∈Z,simpleCoeffUnit D hD q z:=by
  unfold coreSimpleOp
  apply Finset.sum_subset hZ
  intro z hz hn
  apply simpleCoeffUnit_zero
  intro x
  by_contra h
  exact hn (simpleCoeffLabels_mem D q x z h)

lemma coreSimpleOp_add (q r:CoreSimpleFn (Γ:=Γ) D):
    coreSimpleOp D hD (q+r)=coreSimpleOp D hD q+coreSimpleOp D hD r:=by
  let Z:=simpleCoeffLabels D (q+r)∪simpleCoeffLabels D q∪simpleCoeffLabels D r
  have h1:simpleCoeffLabels D (q+r)⊆Z:=(Finset.subset_union_left).trans Finset.subset_union_left
  have h2:simpleCoeffLabels D q⊆Z:=(Finset.subset_union_right).trans Finset.subset_union_left
  have h3:simpleCoeffLabels D r⊆Z:=Finset.subset_union_right
  simp only [coreSimpleOp_sum_on D hD (q+r) Z h1,coreSimpleOp_sum_on D hD q Z h2,coreSimpleOp_sum_on D hD r Z h3,
    simpleCoeffUnit_add,Finset.sum_add_distrib]

lemma coreSimpleOp_smul (c:ℂ)(q:CoreSimpleFn (Γ:=Γ) D):
    coreSimpleOp D hD (c•q)=c•coreSimpleOp D hD q:=by
  let Z:=simpleCoeffLabels D (c•q)∪simpleCoeffLabels D q
  rw [coreSimpleOp_sum_on D hD (c•q) Z Finset.subset_union_left,coreSimpleOp_sum_on D hD q Z Finset.subset_union_right]
  simp only [simpleCoeffUnit_smul,Finset.smul_sum]

def coreSimpleOpLinear : CoreSimpleFn (Γ:=Γ) D →ₗ[ℂ]OrbitOp (Γ:=Γ) D where
  toFun:=coreSimpleOp D hD
  map_add':=coreSimpleOp_add D hD
  map_smul':=coreSimpleOp_smul D hD

lemma coreSimpleOp_mem (q:CoreSimpleFn (Γ:=Γ) D):coreSimpleOp D hD q∈TrueOrbitVNSet D hD:=by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  unfold coreSimpleOp
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  exact (Set.mem_centralizer_iff.mp hB _ ⟨_,_,_,_,_,z.1,z.2,rfl⟩).symm

end
end R407
