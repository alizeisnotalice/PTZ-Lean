import R407.ActualCommonCore
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 360000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma coreSimpleOp_localBasis_ae (q:CoreSimpleFn (Γ:=Γ) D)(W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s:Γ):
    (coreSimpleOp D hD q (orbitLocalBasis D hD W hW hWf s):((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈W∧p.2=1 then q p.1.1 (p.1.2,s) else 0:=by
  let f:=orbitLocalBasis D hD W hW hWf s
  have hunit (z:Γ×Γ):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,simpleCoeffUnit D hD q z f p=
      if p.1.1.val∈W∧p.2=1∧p.1.2=z.1∧s=z.2 then q p.1.1 z else 0:=
    weightedMatrixUnit_localBasis_ae D hD (fun x=>q x z)
      (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using (q.map (fun a:Γ×Γ→₀ℂ=>a z)).measurable)
      (simpleCoeffBound_nonneg D q z) (simpleCoeffBound_valid D q z) W hW hWf s z.1 z.2
  filter_upwards [orbitOp_sum_ae D (simpleCoeffLabels D q) (simpleCoeffUnit D hD q) f,ae_all_iff.mpr hunit] with p h1 h2
  change (∑ z∈simpleCoeffLabels D q,simpleCoeffUnit D hD q z) f p=_
  rw [h1]
  simp_rw [h2]
  by_cases hx:p.1.1.val∈W∧p.2=1
  · rw [if_pos hx]
    simp only [hx.1,hx.2,true_and]
    by_cases hz:(p.1.2,s)∈simpleCoeffLabels D q
    · rw [Finset.sum_eq_single_of_mem _ hz]
      · simp
      · intro z hz' hne
        apply if_neg
        intro he
        exact hne (Prod.ext he.1.symm he.2.symm)
    · have hz':q p.1.1 (p.1.2,s)=0:=by
        by_contra h
        exact hz (simpleCoeffLabels_mem D q p.1.1 _ h)
      rw [hz']
      apply Finset.sum_eq_zero
      intro z hz'
      have hne:¬(p.1.2=z.1∧s=z.2):=by
        intro he
        have heq:z=(p.1.2,s):=Prod.ext he.1.symm he.2.symm
        exact hz (heq ▸ hz')
      rw [if_neg hne]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro z hz
    apply if_neg
    intro h
    exact hx ⟨h.1,h.2.1⟩

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)

/-- Every actual sparse simple matrix field is the spatial coefficient
convolution operator, established on true local basis vectors and then
by faithfulness on the concrete VN algebra. -/
theorem coreSimple_actual_coeff_operator (q:CoreSimpleFn (Γ:=Γ) D)
    (a:Γ→RealMat d→ℂ)(ha:∀g,Measurable (a g))(C:Γ→ℝ)(hC:∀g x,‖a g x‖≤C g)
    (F:Finset Γ)(hF:∀g∉F,∀x,a g x=0)
    (hEq:∀x:D,∀t s:Γ,actualField ρ a x.val t s=q x (t,s)):
    finiteOrbitOp ρ D hD a ha C hC F=coreSimpleOp D hD q:=by
  let T:=finiteOrbitOp ρ D hD a ha C hC F
  let S:=coreSimpleOp D hD q
  have hTm:=finiteOrbitOp_mem_tensor ρ D hD a ha C hC F
  have hSm:=coreSimpleOp_mem D hD q
  have hDiff:=trueOrbitVN_sub D hD T S hTm hSm
  have hBasis (W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s:Γ):
      (T-S) (orbitLocalBasis D hD W hW hWf s)=0:=by
    rw [ContinuousLinearMap.sub_apply,sub_eq_zero]
    apply Lp.ext
    filter_upwards [finiteOrbitOp_localBasis_ae ρ D hD a ha C hC F hF W hW hWf s,
      coreSimpleOp_localBasis_ae D hD q W hW hWf s] with p hp hq
    change T (orbitLocalBasis D hD W hW hWf s) p=S (orbitLocalBasis D hD W hW hWf s) p
    rw [hp,hq,hEq p.1.1 p.1.2 s]
  have hZero:localizedTraceWeight D hD (star (T-S)*(T-S))=0:=by
    unfold localizedTraceWeight
    simp_rw [actual_square_inner,hBasis,norm_zero,zero_pow (by norm_num:2≠0),ENNReal.ofReal_zero,Finset.sum_const_zero,iSup_const]
    exact le_antisymm (iSup_le (fun _=>le_rfl)) (zero_le _)
  exact sub_eq_zero.mp (localizedTraceWeight_faithful D hD (T-S) hDiff hZero)

def sparseGroupLabels (q:CoreSimpleFn (Γ:=Γ) D):Finset Γ:=
  (simpleCoeffLabels D q).image (fun z=>z.1*z.2⁻¹)

def sparseCoeffUniformBound (q:CoreSimpleFn (Γ:=Γ) D):ℝ:=∑z∈simpleCoeffLabels D q,simpleCoeffBound D q z
lemma sparseCoeffUniformBound_nonneg (q:CoreSimpleFn (Γ:=Γ) D):0≤sparseCoeffUniformBound D q:=
  Finset.sum_nonneg (fun z _=>simpleCoeffBound_nonneg D q z)
lemma coreRawField_bound (q:CoreSimpleFn (Γ:=Γ) D)(x:RealMat d)(t s:Γ):
    ‖coreRawField D q x t s‖≤sparseCoeffUniformBound D q:=by
  unfold coreRawField
  split
  · rename_i hx
    by_cases hq:q ⟨x,hx⟩ (t,s)=0
    · rw [hq,norm_zero];exact sparseCoeffUniformBound_nonneg D q
    · exact (simpleCoeffBound_valid D q (t,s) ⟨x,hx⟩).trans
        (Finset.single_le_sum (fun z _=>simpleCoeffBound_nonneg D q z) (simpleCoeffLabels_mem D q ⟨x,hx⟩ _ hq))
  · rw [norm_zero];exact sparseCoeffUniformBound_nonneg D q

variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
lemma sparseRecovered_bound (q:CoreSimpleFn (Γ:=Γ) D)(g:Γ)(ξ:RealMat d):
    ‖recoveredCoeff e (coreRawField D q) g ξ‖≤sparseCoeffUniformBound D q:=by
  unfold recoveredCoeff
  split
  · exact coreRawField_bound D q _ _ _
  · rw [norm_zero];exact sparseCoeffUniformBound_nonneg D q
lemma sparseRecovered_support (q:CoreSimpleFn (Γ:=Γ) D)(g:Γ)(hg:g∉sparseGroupLabels D q)(ξ:RealMat d):
    recoveredCoeff e (coreRawField D q) g ξ=0:=by
  unfold recoveredCoeff
  split
  · rename_i hx
    let p:=e.symm ⟨ξ,hx⟩
    change coreRawField D q p.1.val p.2 (g⁻¹*p.2)=0
    rw [coreRawField_inside]
    by_contra hn
    have hz:=simpleCoeffLabels_mem D q p.1 (p.2,g⁻¹*p.2) hn
    exact hg (Finset.mem_image.mpr ⟨_,hz,by group⟩)
  · rfl
include he in
/-- The recovered genuine partial Fourier coefficients of a finite
sparse matrix field give precisely its bounded actual spatial VN operator. -/
theorem sparseRecovered_actual_convolution (q:CoreSimpleFn (Γ:=Γ) D):
    finiteOrbitOp ρ D hD (recoveredCoeff e (coreRawField D q))
      (recoveredCoeff_measurable e _ (coreRawField_measurable D hD q))
      (fun _=>sparseCoeffUniformBound D q) (sparseRecovered_bound D e q) (sparseGroupLabels D q)=coreSimpleOp D hD q:=by
  apply coreSimple_actual_coeff_operator D hD ρ q _ _ _ _ _ (sparseRecovered_support D e q)
  intro x t s
  rw [recoveredCoeff_exact ρ e he,coreRawField_inside]
end
end R407
