import R407.ActualBlockTraceP
import R407.ActualWeakConvolution
import R407.ActualL2Intertwine
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (E:Set (RealMat d)) (hE:MeasurableSet E)
variable {I:Type*} [Fintype I] (ι:I↪Γ)

def finiteBlockField (A:Matrix I I ℂ) (x:RealMat d) (t s:Γ) : ℂ :=
  ∑i:I,∑j:I, if x∈E∧t=ι i∧s=ι j then A i j else 0

include hE in
lemma finiteBlockField_measurable (A:Matrix I I ℂ) (t s:Γ) :
    Measurable (fun x=>finiteBlockField E ι A x t s) := by
  unfold finiteBlockField
  apply Finset.measurable_sum
  intro i hi
  apply Finset.measurable_sum
  intro j hj
  by_cases ht:t=ι i∧s=ι j
  · simpa [ht] using (measurable_const.indicator hE : Measurable (E.indicator (fun _=>A i j)))
  · simp [ht,measurable_const]

lemma finiteBlockField_inside (A:Matrix I I ℂ) (x:RealMat d) (hx:x∈E) (i j:I) :
    finiteBlockField E ι A x (ι i) (ι j)=A i j := by
  unfold finiteBlockField
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hx]
    · intro k hk hne; simp [ι.injective.eq_iff,Ne.symm hne]
    · simp
  · intro k hk hne; simp [ι.injective.eq_iff,Ne.symm hne]
  · simp

lemma finiteBlockField_outside (A:Matrix I I ℂ) (x:RealMat d) (t s:Γ)
    (h:x∉E∨t∉Set.range ι∨s∉Set.range ι) : finiteBlockField E ι A x t s=0 := by
  unfold finiteBlockField
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  rw [if_neg]
  intro hp
  rcases h with hx|ht|hs
  · exact hx hp.1
  · exact ht ⟨i,hp.2.1.symm⟩
  · exact hs ⟨j,hp.2.2.symm⟩

lemma finiteBlockField_norm (A:Matrix I I ℂ) (x:RealMat d) (t s:Γ) :
    ‖finiteBlockField E ι A x t s‖≤∑i:I,∑j:I,‖A i j‖ := by
  unfold finiteBlockField
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  by_cases h:x∈E∧t=ι i∧s=ι j <;> simp [h]

lemma finiteBlockField_energy (A:Matrix I I ℂ) (x:RealMat d) :
    (∑'t:Γ,∑'s:Γ,‖finiteBlockField E ι A x t s‖ₑ^2)=
      E.indicator (fun _=>∑i:I,∑j:I,‖A i j‖ₑ^2) x := by
  by_cases hx:x∈E
  · let F:Finset Γ:=Finset.univ.map ι
    have hrow(t:Γ)(ht:t∉F): (∑'s:Γ,‖finiteBlockField E ι A x t s‖ₑ^2)=0 := by
      have ht':t∉Set.range ι:=by simpa [F] using ht
      simp_rw [finiteBlockField_outside E ι A x t _ (Or.inr (Or.inl ht')),enorm_zero,zero_pow (by norm_num:2≠0),tsum_zero]
    rw [tsum_eq_sum hrow,indicator_of_mem hx]
    rw [show F=Finset.univ.map ι from rfl,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i hi
    have hcol(s:Γ)(hs:s∉F):‖finiteBlockField E ι A x (ι i) s‖ₑ^2=0 := by
      have hs':s∉Set.range ι:=by simpa [F] using hs
      simp [finiteBlockField_outside E ι A x (ι i) s (Or.inr (Or.inr hs'))]
    rw [tsum_eq_sum hcol,show F=Finset.univ.map ι from rfl,Finset.sum_map]
    simp_rw [finiteBlockField_inside E ι A x hx]
  · simp_rw [finiteBlockField_outside E ι A x _ _ (Or.inl hx),enorm_zero,zero_pow (by norm_num:2≠0),tsum_zero]
    exact (indicator_of_notMem hx _).symm

lemma orbitOp_sum_ae {J:Type*} (F:Finset J) (B:J→OrbitOp (Γ:=Γ) D) (f:orbitHilbert (Γ:=Γ) D) :
    (((∑j∈F,B j) f):((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>∑j∈F,(B j f) p := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,ContinuousLinearMap.zero_apply];exact Lp.coeFn_zero ℂ 2 _
  | @insert j F hj ih =>
    rw [Finset.sum_insert hj,ContinuousLinearMap.add_apply]
    filter_upwards [ih,Lp.coeFn_add (B j f) ((∑i∈F,B i) f)] with p hp he
    change ((B j f)+((∑i∈F,B i) f)) p=_
    rw [he,Finset.sum_insert hj]
    change B j f p+((∑i∈F,B i) f) p=_
    rw [hp]

lemma localizedMatrixUnit_localBasis_ae (W:Set (RealMat d)) (hW:MeasurableSet W) (hWf:volume W<∞)
    (s t u:Γ) :
    (localizedMatrixUnit D hD E hE t u (orbitLocalBasis D hD W hW hWf s):((D×Γ)×Γ)→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈W∧p.2=1 then
        (if p.1.1.val∈E∧p.1.2=t∧s=u then 1 else 0) else 0 := by
  let f:=orbitLocalBasis D hD W hW hWf s
  have hb:∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,p.1.2=t→
        f ((p.1.1,u),p.2)=(localizedBasisSet D W s).indicator (fun _=>1) ((p.1.1,u),p.2) := by
    have h:= (orbitShiftMap_preserving D hD (t*u⁻¹)).quasiMeasurePreserving.ae (orbitLocalBasis_ae D hD W hW hWf s)
    filter_upwards [h] with p hp hpt
    have htu:(t*u⁻¹)⁻¹*t=u:=by group
    simpa only [orbitShiftMap,hpt,htu] using hp
  filter_upwards [localizedMatrixUnit_ae D hD E hE t u f,hb] with p hp hb
  change localizedMatrixUnit D hD E hE t u f p=_
  rw [hp]
  by_cases h1:p.1.1.val∈E∧p.1.2=t
  · rw [if_pos h1,hb h1.2]
    by_cases h2:p.1.1.val∈W <;> by_cases h3:p.2=1 <;>
      by_cases h4:s=u <;> simp [localizedBasisSet,h1.1,h1.2,h2,h3,h4,eq_comm]
  · rw [if_neg h1]
    by_cases h2:p.1.1.val∈W∧p.2=1
    · rw [if_pos h2,if_neg (fun h=>h1 ⟨h.1,h.2.1⟩)]
    · simp [h2]

lemma finiteBlockOp_localBasis_ae (A:Matrix I I ℂ) (W:Set (RealMat d)) (hW:MeasurableSet W)
    (hWf:volume W<∞) (s:Γ) :
    (finiteBlockOp D hD E hE ι A (orbitLocalBasis D hD W hW hWf s):((D×Γ)×Γ)→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈W∧p.2=1 then finiteBlockField E ι A p.1.1.val p.1.2 s else 0 := by
  let f:=orbitLocalBasis D hD W hW hWf s
  let U:=fun i j:I=>localizedMatrixUnit D hD E hE (ι i) (ι j)
  let B:=fun i j:I=>A i j • U i j
  have hs(i:I):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      ((∑j:I,B i j) f) p=∑j:I,(B i j f) p := orbitOp_sum_ae D Finset.univ (B i) f
  have hsm(i j:I):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      (B i j f) p=A i j*((U i j) f) p := by
    exact Lp.coeFn_smul (A i j) (U i j f)
  have hu(i j:I):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      (U i j f) p=if p.1.1.val∈W∧p.2=1 then
        (if p.1.1.val∈E∧p.1.2=ι i∧s=ι j then 1 else 0) else 0 :=
    localizedMatrixUnit_localBasis_ae D hD E hE W hW hWf s (ι i) (ι j)
  filter_upwards [orbitOp_sum_ae D Finset.univ (fun i=>∑j:I,B i j) f,
    ae_all_iff.mpr hs,ae_all_iff.mpr (fun i=>ae_all_iff.mpr (hsm i)),
    ae_all_iff.mpr (fun i=>ae_all_iff.mpr (hu i))] with p h1 h2 h3 h4
  change ((∑i:I,∑j:I,B i j) f) p=_
  rw [h1]
  simp_rw [h2,h3,h4]
  by_cases hx:p.1.1.val∈W∧p.2=1
  · simp only [hx,if_pos]
    unfold finiteBlockField
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:p.1.1.val∈E∧p.1.2=ι i∧s=ι j <;> simp [h]
  · simp [hx]

/-- The true finite spatial block coincides with the actual finite-label
coefficient convolution operator whenever its Fourier entries are the
recovered field. Equality uses faithfulness of the true localized trace. -/
theorem finiteBlock_actual_coeff_operator (A:Matrix I I ℂ)
    (a:Γ→RealMat d→ℂ) (ha:∀g,Measurable (a g)) (C:Γ→ℝ) (hC:∀g x,‖a g x‖≤C g)
    (F:Finset Γ) (hF:∀g∉F,∀x,a g x=0)
    (hProof:∀x∈D,∀t s,actualField ρ a x t s=finiteBlockField E ι A x t s) :
    finiteOrbitOp ρ D hD a ha C hC F=finiteBlockOp D hD E hE ι A := by
  let T:=finiteOrbitOp ρ D hD a ha C hC F
  let S:=finiteBlockOp D hD E hE ι A
  have hT:=finiteOrbitOp_mem_tensor ρ D hD a ha C hC F
  have hS:=finiteBlockOp_mem D hD E hE ι A
  have hDiff:T-S∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
    apply Set.mem_centralizer_iff.mpr
    intro B hB
    rw [mul_sub,sub_mul,Set.mem_centralizer_iff.mp hT B hB,Set.mem_centralizer_iff.mp hS B hB]
  have hBasis(W:Set (RealMat d))(hW:MeasurableSet W)(hWf:volume W<∞)(s:Γ):
      (T-S) (orbitLocalBasis D hD W hW hWf s)=0 := by
    rw [ContinuousLinearMap.sub_apply,sub_eq_zero]
    apply Lp.ext
    filter_upwards [finiteOrbitOp_localBasis_ae ρ D hD a ha C hC F hF W hW hWf s,
      finiteBlockOp_localBasis_ae D hD E hE ι A W hW hWf s] with p hp hq
    change T (orbitLocalBasis D hD W hW hWf s) p=S (orbitLocalBasis D hD W hW hWf s) p
    rw [hp,hq,hProof p.1.1.val p.1.1.property]
  have hZero:localizedTraceWeight D hD (star (T-S)*(T-S))=0 := by
    unfold localizedTraceWeight
    simp_rw [actual_square_inner,hBasis,norm_zero,zero_pow (by norm_num:2≠0),ENNReal.ofReal_zero,Finset.sum_const_zero,iSup_const]
    exact le_antisymm (iSup_le (fun _=>le_rfl)) (zero_le _)
  exact sub_eq_zero.mp (localizedTraceWeight_faithful D hD (T-S) hDiff hZero)


def finiteBlockLabels : Finset Γ :=
  (Finset.univ.product (Finset.univ:Finset I)).image (fun p:I×I=>ι p.1*(ι p.2)⁻¹)

lemma finiteBlock_recovered_support (A:Matrix I I ℂ) (e:D×Γ≃ᵐnonsingular d)
    (g:Γ) (hg:g∉finiteBlockLabels ι) (ξ:RealMat d) :
    recoveredCoeff e (finiteBlockField E ι A) g ξ=0 := by
  unfold recoveredCoeff
  split
  · rename_i hx
    let p:=e.symm ⟨ξ,hx⟩
    change finiteBlockField E ι A p.1.val p.2 (g⁻¹*p.2)=0
    unfold finiteBlockField
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg]
    intro h
    apply hg
    apply Finset.mem_image.mpr
    refine ⟨(i,j),by simp,?_⟩
    change ι i*(ι j)⁻¹=g
    have hh:g⁻¹*ι i=ι j:=by simpa only [h.2.1] using h.2.2
    rw [←hh]
    group
  · rfl

lemma finiteBlock_recovered_bound (A:Matrix I I ℂ) (e:D×Γ≃ᵐnonsingular d)
    (g:Γ) (ξ:RealMat d) :
    ‖recoveredCoeff e (finiteBlockField E ι A) g ξ‖≤∑i:I,∑j:I,‖A i j‖ := by
  unfold recoveredCoeff
  split
  · exact finiteBlockField_norm E ι A _ _ _
  · simp only [norm_zero];positivity

variable (e:D×Γ≃ᵐnonsingular d)
variable (he:∀p:D×Γ,(e p).val=realDualAct ρ p.2 p.1.val)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

include he hdis in
/-- Actual finite block recovered coefficients are finite-label, uniformly
bounded, and in true Haar L². Their Fourier-side operator is literally the
genuine finite matrix unit operator, with no change to trace semantics. -/
theorem finiteBlock_true_Haar_witness (A:Matrix I I ℂ) (hED:E⊆D) (hEf:volume E<∞) :
    ∃ f:HaarHilbert (actualHaar ρ),
      (∀t s:Γ,(fun x=>actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s)
        =ᵐ[volume.restrict D] (fun x=>finiteBlockField E ι A x t s)) ∧
      finiteOrbitOp ρ D hD (recoveredCoeff e (finiteBlockField E ι A))
        (recoveredCoeff_measurable e _ (finiteBlockField_measurable E hE ι A))
        (fun _=>∑i:I,∑j:I,‖A i j‖)
        (fun g ξ=>finiteBlock_recovered_bound D E ι A e g ξ) (finiteBlockLabels ι)
      =finiteBlockOp D hD E hE ι A := by
  have hEfield:∫⁻x in D,∑'t:Γ,∑'s:Γ,‖finiteBlockField E ι A x t s‖ₑ^2 ∂volume<∞ := by
    simp_rw [finiteBlockField_energy E ι A]
    rw [lintegral_indicator hE,lintegral_const,Measure.restrict_restrict hE,Measure.restrict_apply_univ,inter_eq_left.mpr hED]
    apply ENNReal.mul_lt_top _ hEf
    exact ENNReal.sum_lt_top.mpr (fun i hi=>ENNReal.sum_lt_top.mpr (fun j hj=>ENNReal.pow_lt_top enorm_lt_top))
  obtain ⟨f,hf⟩:=actual_coefficient_recovery ρ hD e he hdis (finiteBlockField E ι A)
    (finiteBlockField_measurable E hE ι A) hEfield
  refine ⟨f,hf,?_⟩
  apply finiteBlock_actual_coeff_operator
  · exact fun g hg x=>finiteBlock_recovered_support D E ι A e g hg x
  · exact fun x hx t s=>recoveredCoeff_exact ρ e he (finiteBlockField E ι A) ⟨x,hx⟩ t s

end
end R407
