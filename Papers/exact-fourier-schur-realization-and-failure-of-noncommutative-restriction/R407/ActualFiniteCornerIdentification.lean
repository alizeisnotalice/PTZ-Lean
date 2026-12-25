import R407.ActualFiniteCornerField
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)

lemma restrictedLocalField_output_ae (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (W:Set (RealMat d))(hW:MeasurableSet W)(s:Γ):
    (T (orbitLocalBasis D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s):((D×Γ)×Γ)→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>
      if p.1.1.val∈W∧p.2=1 then boundedLocalEntry D hD E hE hEf T p.1.2 s p.1.1 else 0 := by
  letI:=orbitDomain_sigmaFinite D hD
  let X:=E∩W
  let hX:=hE.inter hW
  let hXf:volume X<∞:=(measure_mono inter_subset_left).trans_lt hEf
  let f:=T (orbitLocalBasis D hD X hX hXf s)
  let g:((D×Γ)×Γ)→ℂ:=fun p=>if p.1.1.val∈W∧p.2=1 then boundedLocalEntry D hD E hE hEf T p.1.2 s p.1.1 else 0
  have hf:Measurable (⇑f):=(Lp.stronglyMeasurable f).measurable
  have hg:Measurable g:=by
    apply measurable_from_prod_countable
    intro r
    apply measurable_from_prod_countable
    intro t
    change Measurable (fun x:D=>if x.val∈W∧r=1 then boundedLocalEntry D hD E hE hEf T t s x else 0)
    by_cases hr:r=1
    · simp only [hr,and_true]
      exact Measurable.ite (measurable_subtype_coe hW) (boundedLocalEntry_measurable D hD E hE hEf T t s) measurable_const
    · simp [hr,measurable_const]
  have hFr:f=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>if p.2=1 then f p else 0:=by
    filter_upwards [tensor_localBasis_support D hD T hT X hX hXf s] with p hp
    by_cases hr:p.2=1
    · simp [hr]
    · rw [if_neg hr];exact hp (Or.inr hr)
  have hm:Measurable (fun p:((D×Γ)×Γ)=>if p.2=1 then f p else 0):=
    Measurable.ite ((measurableSet_singleton (1:Γ)).preimage measurable_snd) hf measurable_const
  change f=ᵐ[orbitProductMeasure (Γ:=Γ) D] g
  apply (counted_ae_eq _ hf hg).mpr
  intro r
  apply (counted_ae_eq _ (hf.comp measurable_prodMk_right) (hg.comp measurable_prodMk_right)).mpr
  intro t
  by_cases hr:r=1
  · subst r
    filter_upwards [extractedLocalField_restrict D hD E hE hEf T hT W hW t s,
      boundedLocalEntry_ae D hD E hE hEf T hT t s] with x h1 h2
    change f ((x,t),1)=if x.val∈W then extractedLocalField D hD E hE hEf T t s x else 0 at h1
    change f ((x,t),1)=g ((x,t),1)
    rw [h1]
    simp [g,h2]
  · filter_upwards [orbitSlice_ae_eq D hD hf hm hFr t r] with x hx
    change f ((x,t),r)=if r=1 then f ((x,t),r) else 0 at hx
    change f ((x,t),r)=g ((x,t),r)
    simpa [g,hr] using hx

/-- Exact genuine measurable matrix unit representation of EVERY finite
spatial corner of ANY actual bounded von Neumann operator. Entries are
constructed through its local action, clipped only on a null set. -/
theorem actual_finiteCorner_weighted_representation (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))(F:Finset Γ):
    finiteOrbitProjection D E hE F*T*finiteOrbitProjection D E hE F =
      weightedFiniteCorner D hD E hE hEf T F := by
  let P:=finiteOrbitProjection D E hE F
  let A:=P*T*P
  let B:=weightedFiniteCorner D hD E hE hEf T F
  have hP:=finiteOrbitProjection_mem D hD E hE F
  have hA:=actual_bicomm_mul _ (actual_bicomm_mul _ hP hT) hP
  have hB:=weightedFiniteCorner_mem D hD E hE hEf T F
  have hDiff:A-B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
    apply Set.mem_centralizer_iff.mpr
    intro Y hY
    rw [mul_sub,sub_mul,Set.mem_centralizer_iff.mp hA Y hY,Set.mem_centralizer_iff.mp hB Y hY]
  have hb(W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s:Γ):
      (A-B) (orbitLocalBasis D hD W hW hWf s)=0 := by
    rw [ContinuousLinearMap.sub_apply,sub_eq_zero]
    let v:=orbitLocalBasis D hD W hW hWf s
    have hPv:=finiteOrbitProjection_localBasis_general D hD E hE hEf F W hW hWf s
    have hBv:=weightedFiniteCorner_basis_ae D hD E hE hEf T F W hW hWf s
    change A v=B v
    by_cases hs:s∈F
    · rw [if_pos hs] at hPv
      have hAv:A v=P (T (orbitLocalBasis D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s)):=by
        change P (T (P v))=_
        rw [hPv]
      rw [hAv]
      apply Lp.ext
      filter_upwards [finiteOrbitProjection_ae D E hE F (T (orbitLocalBasis D hD (E∩W) (hE.inter hW) ((measure_mono inter_subset_left).trans_lt hEf) s)),
        restrictedLocalField_output_ae D hD E hE hEf T hT W hW s,hBv] with p h1 h2 h3
      change P _ p=B v p
      rw [h1,h2,h3]
      by_cases h1:p.1.1.val∈E <;> by_cases h2:p.1.1.val∈W <;> by_cases h3:p.2=1 <;>
        by_cases h4:p.1.2∈F <;> simp [h1,h2,h3,h4,hs,boundedLocalEntry]
    · rw [if_neg hs] at hPv
      have hAv:A v=0:=by change P (T (P v))=0;rw [hPv,map_zero,map_zero]
      rw [hAv]
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D),hBv] with p hz hh
      change (0:orbitHilbert (Γ:=Γ) D) p=B v p
      rw [hh]
      simp only [hs,and_false,if_false]; exact hz
  have hZero:localizedTraceWeight D hD (star (A-B)*(A-B))=0 := by
    unfold localizedTraceWeight
    simp_rw [actual_square_inner,hb,norm_zero,zero_pow (by norm_num:2≠0),ENNReal.ofReal_zero,Finset.sum_const_zero,iSup_const]
    exact le_antisymm (iSup_le (fun _=>le_rfl)) (zero_le _)
  exact sub_eq_zero.mp (localizedTraceWeight_faithful D hD (A-B) hDiff hZero)
end
end R407
