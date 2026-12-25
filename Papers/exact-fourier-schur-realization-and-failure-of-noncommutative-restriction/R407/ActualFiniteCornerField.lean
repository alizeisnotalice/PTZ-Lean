import R407.ActualLocalFieldExtraction
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)

def boundedLocalEntry (T:OrbitOp (Γ:=Γ) D)(t s:Γ)(x:D):ℂ :=
  if x.val∈E ∧ ‖extractedLocalField D hD E hE hEf T t s x‖≤‖T‖
    then extractedLocalField D hD E hE hEf T t s x else 0

lemma boundedLocalEntry_measurable (T:OrbitOp (Γ:=Γ) D)(t s:Γ):
    Measurable (boundedLocalEntry D hD E hE hEf T t s):=by
  unfold boundedLocalEntry
  exact Measurable.ite ((measurable_subtype_coe hE).inter
    (measurableSet_le (extractedLocalField_measurable D hD E hE hEf T t s).norm measurable_const))
    (extractedLocalField_measurable D hD E hE hEf T t s) measurable_const

lemma boundedLocalEntry_bound (T:OrbitOp (Γ:=Γ) D)(t s:Γ)(x:D):
    ‖boundedLocalEntry D hD E hE hEf T t s x‖≤‖T‖ := by
  unfold boundedLocalEntry
  split
  · rename_i hh;exact hh.2
  · simp [norm_nonneg T]

theorem boundedLocalEntry_ae (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(t s:Γ):
    boundedLocalEntry D hD E hE hEf T t s=ᵐ[orbitDomainMeasure D] extractedLocalField D hD E hE hEf T t s := by
  filter_upwards [extractedLocalField_ae_bound D hD E hE hEf T hT t s,
    extractedLocalField_zero_outside D hD E hE hEf T hT t s] with x hb hz
  change boundedLocalEntry D hD E hE hEf T t s x=extractedLocalField D hD E hE hEf T t s x
  unfold boundedLocalEntry
  by_cases hh:x.val∈E <;> simp [hh,hb,hz]

lemma finiteOrbitProjection_localBasis_general (F:Finset Γ)(W:Set (RealMat d))(hW:MeasurableSet W)
    (hWf:volume W<∞)(s:Γ):
    finiteOrbitProjection D E hE F (orbitLocalBasis D hD W hW hWf s)=
      if s∈F then orbitLocalBasis D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s else 0 := by
  by_cases hs:s∈F
  · rw [if_pos hs]
    apply Lp.ext
    filter_upwards [finiteOrbitProjection_ae D E hE F (orbitLocalBasis D hD W hW hWf s),
      orbitLocalBasis_ae D hD W hW hWf s,
      orbitLocalBasis_ae D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s] with p h1 h2 h3
    rw [h1,h2,h3]
    by_cases h1:p.1.1.val∈E <;> by_cases h2:p.1.1.val∈W <;> by_cases h3:p.1.2=s <;>
      by_cases h4:p.2=1 <;> simp [localizedBasisSet,h1,h2,h3,h4,hs]
  · rw [if_neg hs]
    apply Lp.ext
    filter_upwards [finiteOrbitProjection_ae D E hE F (orbitLocalBasis D hD W hW hWf s),
      orbitLocalBasis_ae D hD W hW hWf s,Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with p h1 h2 h3
    rw [h1,h2,show (0:orbitHilbert (Γ:=Γ) D) p=0 from h3]
    by_cases h3:p.1.2=s <;> simp [localizedBasisSet,h3,hs]

def weightedFiniteCorner (T:OrbitOp (Γ:=Γ) D)(F:Finset Γ):OrbitOp (Γ:=Γ) D :=
  ∑t∈F,∑s∈F,orbitMatrixUnit D hD (boundedLocalEntry D hD E hE hEf T t s)
    (boundedLocalEntry_measurable D hD E hE hEf T t s) (norm_nonneg T)
    (boundedLocalEntry_bound D hD E hE hEf T t s) t s

lemma weightedFiniteCorner_mem (T:OrbitOp (Γ:=Γ) D)(F:Finset Γ):
    weightedFiniteCorner D hD E hE hEf T F∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  unfold weightedFiniteCorner
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro s hs
  exact (Set.mem_centralizer_iff.mp hB _ ⟨_,_,_,_,_,t,s,rfl⟩).symm

lemma weightedMatrixUnit_localBasis_ae (a:D→ℂ)(ha:Measurable a){C:ℝ}(hC0:0≤C)(hC:∀x,‖a x‖≤C)
    (W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s t u:Γ):
    (orbitMatrixUnit D hD a ha hC0 hC t u (orbitLocalBasis D hD W hW hWf s):((D×Γ)×Γ)→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>
      if p.1.1.val∈W∧p.2=1∧p.1.2=t∧s=u then a p.1.1 else 0 := by
  let f:=orbitLocalBasis D hD W hW hWf s
  have hb:∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,p.1.2=t→
        f ((p.1.1,u),p.2)=(localizedBasisSet D W s).indicator (fun _=>1) ((p.1.1,u),p.2) := by
    have h:= (orbitShiftMap_preserving D hD (t*u⁻¹)).quasiMeasurePreserving.ae (orbitLocalBasis_ae D hD W hW hWf s)
    filter_upwards [h] with p hp hpt
    have htu:(t*u⁻¹)⁻¹*t=u:=by group
    simpa only [orbitShiftMap,hpt,htu] using hp
  filter_upwards [orbitMatrixUnit_ae D hD a ha hC0 hC t u f,hb] with p hp hb
  change orbitMatrixUnit D hD a ha hC0 hC t u f p=_
  rw [hp]
  by_cases ht:p.1.2=t
  · rw [if_pos ht,hb ht]
    by_cases hw:p.1.1.val∈W <;> by_cases hr:p.2=1 <;> by_cases hu:s=u <;>
      simp [localizedBasisSet,ht,hw,hr,hu,eq_comm]
  · simp [ht]

lemma weightedFiniteCorner_basis_ae (T:OrbitOp (Γ:=Γ) D)(F:Finset Γ)
    (W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s:Γ):
    (weightedFiniteCorner D hD E hE hEf T F (orbitLocalBasis D hD W hW hWf s):((D×Γ)×Γ)→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>
      if p.1.1.val∈W∧p.2=1∧p.1.2∈F∧s∈F then boundedLocalEntry D hD E hE hEf T p.1.2 s p.1.1 else 0 := by
  let f:=orbitLocalBasis D hD W hW hWf s
  let B(t u:Γ):=orbitMatrixUnit D hD (boundedLocalEntry D hD E hE hEf T t u)
    (boundedLocalEntry_measurable D hD E hE hEf T t u) (norm_nonneg T)
    (boundedLocalEntry_bound D hD E hE hEf T t u) t u
  have hB(t u:Γ):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      B t u f p=if p.1.1.val∈W∧p.2=1∧p.1.2=t∧s=u then boundedLocalEntry D hD E hE hEf T t u p.1.1 else 0:=
    weightedMatrixUnit_localBasis_ae D hD _ _ _ _ W hW hWf s t u
  have hsum(t:Γ):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,((∑u∈F,B t u) f) p=∑u∈F,B t u f p:=
    orbitOp_sum_ae D F (B t) f
  filter_upwards [orbitOp_sum_ae D F (fun t=>∑u∈F,B t u) f,
    ae_all_iff.mpr hsum,ae_all_iff.mpr (fun t=>ae_all_iff.mpr (hB t))] with p h1 h2 h3
  change ((∑t∈F,∑u∈F,B t u) f) p=_
  rw [h1]
  simp_rw [h2,h3]
  by_cases hw:p.1.1.val∈W
  · by_cases hr:p.2=1
    · simp only [hw,hr,true_and]
      by_cases ht:p.1.2∈F
      · by_cases hs:s∈F
        · rw [if_pos ⟨ht,hs⟩,Finset.sum_eq_single_of_mem p.1.2 ht]
          · simp only [true_and]
            rw [Finset.sum_eq_single_of_mem s hs]
            · simp
            · intro u hu hne; simp [Ne.symm hne]
          · intro t ht' hne; simp [Ne.symm hne]
        · rw [if_neg (not_and_of_not_right _ hs)]
          apply Finset.sum_eq_zero
          intro t ht'
          apply Finset.sum_eq_zero
          intro u hu
          have hne:s≠u:=fun h=>hs (h▸hu)
          simp [hne]
      · rw [if_neg (not_and_of_not_left _ ht)]
        apply Finset.sum_eq_zero
        intro t ht'
        have hne:p.1.2≠t:=fun h=>ht (h▸ht')
        simp [hne]
    · simp [hr]
  · simp [hw]

end
end R407
