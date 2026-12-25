import R407.ActualSimpleFieldAlgebra
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

def coreSimpleCell (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range):Set (RealMat d):=
  ((↑):D→RealMat d) '' {x:D|q x=a.val∧a.val≠0}

lemma coreSimpleCell_mem (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range)(x:D):
    x.val∈coreSimpleCell D q a↔q x=a.val∧a.val≠0:=by
  unfold coreSimpleCell
  constructor
  · rintro ⟨y,hy,he⟩
    cases Subtype.ext he
    exact hy
  · exact fun h=>⟨x,h,rfl⟩

include hD in
lemma coreSimpleCell_measurable (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range):MeasurableSet (coreSimpleCell D q a):=by
  apply (MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr
  by_cases ha:a.val≠0
  · convert q.measurableSet_fiber a.val using 1
    ext x
    simp [ha]
  · simp [ha]

lemma coreSimpleCell_sub (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range):coreSimpleCell D q a⊆D :=by
  rintro _ ⟨x,_,rfl⟩;exact x.property

lemma coreSimpleCell_disjoint (q:CoreSimpleFn (Γ:=Γ) D):Pairwise (fun a b:q.range=>Disjoint (coreSimpleCell D q a) (coreSimpleCell D q b)):=by
  intro a b hne
  rw [Set.disjoint_left]
  intro x ha hb
  obtain ⟨y,hy,rfl⟩:=ha
  exact hne (Subtype.ext (hy.1.symm.trans ((coreSimpleCell_mem D q b y).mp hb).1))

include hD in
lemma coreSimpleCell_finite (q:CoreSimpleFn (Γ:=Γ) D)
    (hq:orbitDomainMeasure D {x:D|q x≠0}<∞)(a:q.range):volume (coreSimpleCell D q a)<∞:=by
  have hmeas:MeasurableSet {x:D|q x≠0}:=(q.measurableSet_fiber 0).compl
  have hμ:orbitDomainMeasure D {x:D|q x≠0}=volume (((↑):D→RealMat d) '' {x:D|q x≠0}):=by
    unfold orbitDomainMeasure
    exact Measure.comap_apply ((↑):D→RealMat d) Subtype.val_injective
      (fun s hs=>(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hs) (volume : Measure (RealMat d)) hmeas
  rw [hμ] at hq
  apply (measure_mono _).trans_lt hq
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,by change q x≠0;rw [hx.1];exact hx.2,rfl⟩

lemma simpleCoeffUnit_as_cells (q:CoreSimpleFn (Γ:=Γ) D)(z:Γ×Γ):
    simpleCoeffUnit D hD q z=∑ a:q.range,a.val z•localizedMatrixUnit D hD (coreSimpleCell D q a)
      (coreSimpleCell_measurable D hD q a) z.1 z.2 :=by
  let U:=fun a:q.range=>localizedMatrixUnit D hD (coreSimpleCell D q a) (coreSimpleCell_measurable D hD q a) z.1 z.2
  ext f
  have ha (a:q.range):∀ᵐ x∂orbitProductMeasure (Γ:=Γ) D,
      (a.val z•U a) f x=a.val z*(if x.1.1.val∈coreSimpleCell D q a∧x.1.2=z.1 then f ((x.1.1,z.2),x.2) else 0):=by
    filter_upwards [localizedMatrixUnit_ae D hD _ (coreSimpleCell_measurable D hD q a) z.1 z.2 f,
      Lp.coeFn_smul (a.val z) (U a f)] with x h1 h2
    change (a.val z•U a f) x=_
    rw [h2]
    change a.val z*U a f x=_
    rw [h1]
  filter_upwards [simpleCoeffUnit_ae D hD q z f,orbitOp_sum_ae D Finset.univ (fun a:q.range=>a.val z•U a) f,
    ae_all_iff.mpr ha] with x h1 h2 h3
  change simpleCoeffUnit D hD q z f x=(∑ a:q.range,a.val z•U a) f x
  rw [h1,h2]
  simp_rw [h3,coreSimpleCell_mem D q]
  by_cases hx:x.1.2=z.1
  · rw [if_pos hx]
    simp only [hx,and_true]
    by_cases hq:q x.1.1=0
    · rw [hq,Finsupp.zero_apply,zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      rw [if_neg (by intro h;exact h.2 h.1.symm),mul_zero]
    · let a:q.range:=⟨q x.1.1,SimpleFunc.mem_range_self q x.1.1⟩
      rw [Finset.sum_eq_single a]
      · rw [if_pos ⟨rfl,hq⟩]
      · intro b hb hne
        rw [if_neg (fun h=>hne (Subtype.ext h.1.symm)),mul_zero]
      · simp
  · simp [hx]

def coreFieldLabels (q:CoreSimpleFn (Γ:=Γ) D):Finset Γ:=q.range.biUnion matrixCoreLabels
lemma coreFieldLabels_mem (q:CoreSimpleFn (Γ:=Γ) D)(a:q.range):matrixCoreLabels a.val⊆coreFieldLabels D q:=
  fun _ ht=>Finset.mem_biUnion.mpr ⟨a.val,a.property,ht⟩

lemma coreSimpleOp_as_blocks (q:CoreSimpleFn (Γ:=Γ) D)(F:Finset Γ)(hF:∀a:q.range,matrixCoreLabels a.val⊆F):
    coreSimpleOp D hD q=simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈F))
      (coreSimpleCell D q) (coreSimpleCell_measurable D hD q) (fun a=>matrixOnLabels a.val F) :=by
  have hZ:simpleCoeffLabels D q⊆F.product F:=by
    intro z hz
    obtain ⟨a,ha,hz'⟩:=Finset.mem_biUnion.mp hz
    have h:=matrixCoreLabels_mem a z.1 z.2 (Finsupp.mem_support_iff.mp hz')
    exact Finset.mem_product.mpr ⟨hF ⟨a,ha⟩ h.1,hF ⟨a,ha⟩ h.2⟩
  rw [coreSimpleOp_sum_on D hD q _ hZ]
  let C:=fun t s:Γ=>fun a:q.range=>a.val (t,s)•localizedMatrixUnit D hD (coreSimpleCell D q a)
    (coreSimpleCell_measurable D hD q a) t s
  simp_rw [simpleCoeffUnit_as_cells D hD q]
  change (∑ z∈F.product F,∑ a:q.range,C z.1 z.2 a)=_
  calc
    _=∑ t∈F,∑ s∈F,∑ a:q.range,C t s a:=Finset.sum_product F F _
    _=∑ t∈F,∑ a:q.range,∑ s∈F,C t s a:=Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _=∑ a:q.range,∑ t∈F,∑ s∈F,C t s a:=Finset.sum_comm
    _=_:=by
      unfold simpleBlockOp finiteBlockOp matrixOnLabels
      apply Finset.sum_congr rfl
      intro a ha
      rw [←Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_attach]
      rfl
end
end R407
