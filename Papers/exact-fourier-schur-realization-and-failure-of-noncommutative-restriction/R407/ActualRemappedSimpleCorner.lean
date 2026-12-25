import R407.ActualSimpleCornerApprox
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)
variable {I:Type*}[Fintype I]

def remappedCornerEntry (q:SimpleFunc D (I×I→ℂ))(A:q.range→Matrix I I ℂ)(i j:I)(x:D):ℂ :=
  if x.val∈E then A ⟨q x,q.mem_range_self x⟩ i j else 0

include hE in
lemma remappedCornerEntry_measurable (q:SimpleFunc D (I×I→ℂ))(A:q.range→Matrix I I ℂ)(i j:I):
    Measurable (remappedCornerEntry D E q A i j):=
  by
    let r:(I×I→ℂ)→ℂ:=fun z=>if h:z∈q.range then A ⟨z,h⟩ i j else 0
    have hQ:Measurable (fun x:D=>A ⟨q x,q.mem_range_self x⟩ i j):=by
      convert (q.map r).measurable using 1
      funext x
      rw [SimpleFunc.map_apply]
      unfold r
      rw [dif_pos (q.mem_range_self x)]
    exact Measurable.ite (measurable_subtype_coe hE) hQ measurable_const

lemma remappedCornerEntry_as_units (q:SimpleFunc D (I×I→ℂ))(A:q.range→Matrix I I ℂ)(ι:I↪Γ)(i j:I)
    {C:ℝ}(hC:0≤C)(hB:∀x,‖remappedCornerEntry D E q A i j x‖≤C):
    orbitMatrixUnit D hD (remappedCornerEntry D E q A i j) (remappedCornerEntry_measurable D E hE q A i j)
      hC hB (ι i) (ι j)=
      ∑k:q.range,A k i j • localizedMatrixUnit D hD (simpleCornerCell D E q k)
        (simpleCornerCell_measurable D hD E hE q k) (ι i) (ι j) := by
  ext f
  let U(k:q.range):=localizedMatrixUnit D hD (simpleCornerCell D E q k)
    (simpleCornerCell_measurable D hD E hE q k) (ι i) (ι j)
  let L(k:q.range):=A k i j • U k
  have hU(k:q.range):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,U k f p=
      if p.1.1.val∈simpleCornerCell D E q k∧p.1.2=ι i then f ((p.1.1,ι j),p.2) else 0 :=
    localizedMatrixUnit_ae D hD _ _ _ _ f
  have hL(k:q.range):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,L k f p=A k i j*U k f p:=
    Lp.coeFn_smul _ _
  filter_upwards [orbitMatrixUnit_ae D hD (remappedCornerEntry D E q A i j) (remappedCornerEntry_measurable D E hE q A i j)
    hC hB (ι i) (ι j) f,orbitOp_sum_ae D Finset.univ L f,
    ae_all_iff.mpr hL,ae_all_iff.mpr hU] with p h1 h2 h3 h4
  change orbitMatrixUnit D hD _ _ _ _ _ _ f p=((∑k:q.range,L k) f) p
  rw [h1,h2]
  simp_rw [h3,h4,simpleCornerCell_mem D E q]
  by_cases hx:p.1.1.val∈E
  · by_cases ht:p.1.2=ι i
    · simp only [hx,ht,true_and,and_true,if_pos,remappedCornerEntry]
      let k:q.range:=⟨q p.1.1,q.mem_range_self p.1.1⟩
      rw [Finset.sum_eq_single k]
      · simp [k,remappedCornerEntry,hx]
      · intro b hb hne
        have he:q p.1.1≠b.val:=fun h=>hne (Subtype.ext h.symm)
        simp [he]
      · simp
    · simp [ht]
  · simp [hx,remappedCornerEntry]

lemma remappedCornerBlock_eq_weighted (q:SimpleFunc D (I×I→ℂ))(A:q.range→Matrix I I ℂ)(ι:I↪Γ)
    {C:ℝ}(hC:0≤C)(hb:∀i j x,‖remappedCornerEntry D E q A i j x‖≤C):
    simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q)
      A=
      ∑i:I,∑j:I,orbitMatrixUnit D hD (remappedCornerEntry D E q A i j)
        (remappedCornerEntry_measurable D E hE q A i j) hC (hb i j) (ι i) (ι j) := by
  simp_rw [remappedCornerEntry_as_units D hD E hE q A ι _ _ hC (hb _ _)]
  unfold simpleBlockOp finiteBlockOp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]

end
end R407
