import R407.ActualLocalHaarAverage
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)]
variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(F:Finset Γ)

lemma matrixToCore_add_actual (A B:Matrix F F ℂ):matrixToCore F (A+B)=matrixToCore F A+matrixToCore F B:=by
  ext z
  rcases z with ⟨t,s⟩
  simp only [matrixToCore,Finsupp.onFinset_apply,Finsupp.add_apply]
  by_cases h:t∈F∧s∈F <;> simp [h]
lemma matrixToCore_smul_actual (c:ℂ)(A:Matrix F F ℂ):matrixToCore F (c•A)=c•matrixToCore F A:=by
  ext z
  rcases z with ⟨t,s⟩
  simp only [matrixToCore,Finsupp.onFinset_apply,Finsupp.smul_apply]
  by_cases h:t∈F∧s∈F <;> simp [h]

def matrixToSchattenLinear :Matrix F F ℂ→ₗ[ℂ]ActualSchattenCompletion Γ p where
  toFun A:=coreValueCompletion p (matrixToCore F A)
  map_add' A B:=by rw [matrixToCore_add_actual,coreValueCompletion_add]
  map_smul' c A:=by rw [matrixToCore_smul_actual,coreValueCompletion_smul];rfl

def matrixToSchattenL :Matrix F F ℂ→L[ℂ]ActualSchattenCompletion Γ p:=
  ⟨matrixToSchattenLinear p F,(matrixToSchattenLinear p F).continuous_of_finiteDimensional⟩

lemma matrixToSchattenL_norm (A:Matrix F F ℂ):‖matrixToSchattenL p F A‖=finiteSchatten p A:=by
  change ‖coreValueCompletion p (matrixToCore F A)‖=_
  rw [coreValueCompletion_norm,matrixToCore_norm (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p))]
  rfl

/-- True finite average compression as a linear map of the actual
trace-p core into the finite-dimensional matrix space. -/
def localTraceAverageMatrix :ActualTraceLpCore (Γ:=Γ) D hD p→ₗ[ℂ]Matrix F F ℂ where
  toFun T:=localAverageCompression D hD E hE hEf (Function.Embedding.subtype (fun x=>x∈F)) T.val
  map_add' T U:=by
    ext i j
    change ⟪normalizedOrbitLocalBasis D hD E hE hEf i.val,
      (T.val+U.val) (normalizedOrbitLocalBasis D hD E hE hEf j.val)⟫_ℂ=_
    rw [ContinuousLinearMap.add_apply,inner_add_right]
    rfl
  map_smul' c T:=by
    ext i j
    change ⟪normalizedOrbitLocalBasis D hD E hE hEf i.val,
      (c•T.val) (normalizedOrbitLocalBasis D hD E hE hEf j.val)⟫_ℂ=_
    rw [ContinuousLinearMap.smul_apply,inner_smul_right]
    rfl

def localTraceAverageLinear :ActualTraceLpCore (Γ:=Γ) D hD p→ₗ[ℂ]ActualSchattenCompletion Γ p:=
  (matrixToSchattenLinear p F).comp (localTraceAverageMatrix D hD p E hE hEf F)

lemma localTraceAverageLinear_bound (hE0:volume (D∩E)≠0)(T:ActualTraceLpCore (Γ:=Γ) D hD p):
    ‖localTraceAverageLinear D hD p E hE hEf F T‖≤((volume (D∩E)).toReal⁻¹)^(1/p)*‖T‖:=by
  have hp:0<p:=zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)
  let A:=localAverageCompression D hD E hE hEf (Function.Embedding.subtype (fun x=>x∈F)) T.val
  let v:ℝ:=(volume (D∩E)).toReal
  have hv:0<v:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  have hbudget:=actual_local_compression_trace_budget D hD E hE hEf (Function.Embedding.subtype (fun x=>x∈F)) T.val T.property.1 (Fact.out:(1:ℝ)≤p) hE0
  change ENNReal.ofReal (v*(finiteSchatten p A)^p)≤actualTraceMoment D hD p T.val at hbudget
  have hreal:=ENNReal.toReal_mono T.property.2 hbudget
  rw [ENNReal.toReal_ofReal (mul_nonneg hv.le (Real.rpow_nonneg (finiteSchatten_nonneg p A) _))] at hreal
  have hpower:(finiteSchatten p A)^p≤v⁻¹*(actualTraceMoment D hD p T.val).toReal:=by
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hv).mpr
    linarith only [hreal]
  have hnorm:=Real.rpow_le_rpow (Real.rpow_nonneg (finiteSchatten_nonneg p A) _) hpower (by positivity:0≤1/p)
  rw [←Real.rpow_mul (finiteSchatten_nonneg p A),show p*(1/p)=1 by field_simp,Real.rpow_one,
    Real.mul_rpow (inv_nonneg.mpr hv.le) ENNReal.toReal_nonneg] at hnorm
  change ‖coreValueCompletion p (matrixToCore F A)‖≤_
  rw [coreValueCompletion_norm,matrixToCore_norm hp]
  exact hnorm

def localTraceAverageCoreL (hE0:volume (D∩E)≠0):ActualTraceLpCore (Γ:=Γ) D hD p→L[ℂ]ActualSchattenCompletion Γ p:=
  (localTraceAverageLinear D hD p E hE hEf F).mkContinuous (((volume (D∩E)).toReal⁻¹)^(1/p))
    (localTraceAverageLinear_bound D hD p E hE hEf F hE0)

def localTraceAverageL (hE0:volume (D∩E)≠0):ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualSchattenCompletion Γ p:=
  (localTraceAverageCoreL D hD p E hE hEf F hE0).extend UniformSpace.Completion.toComplL UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe (ActualTraceLpCore (Γ:=Γ) D hD p))
lemma localTraceAverageL_on_core (hE0:volume (D∩E)≠0)(T:ActualTraceLpCore (Γ:=Γ) D hD p):
    localTraceAverageL D hD p E hE hEf F hE0 (T:ActualTraceLpCompletion D hD p)=localTraceAverageLinear D hD p E hE hEf F T:=
  ContinuousLinearMap.extend_eq _ _ _ _ _

/-- The exact finite average trace receiver is dominated at the correct
spatial volume exponent, on the entire true trace-p completion. -/
theorem localTraceAverageL_bound (hE0:volume (D∩E)≠0)(T:ActualTraceLpCompletion (Γ:=Γ) D hD p):
    ‖localTraceAverageL D hD p E hE hEf F hE0 T‖≤((volume (D∩E)).toReal⁻¹)^(1/p)*‖T‖:=by
  refine UniformSpace.Completion.induction_on T ?_ ?_
  · exact isClosed_le (localTraceAverageL D hD p E hE hEf F hE0).continuous.norm
      (continuous_const.mul continuous_norm)
  · intro x
    rw [localTraceAverageL_on_core,UniformSpace.Completion.norm_coe]
    exact localTraceAverageLinear_bound D hD p E hE hEf F hE0 x

section Physical
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

def localHaarAverageMatrix (f:HaarHilbert (actualHaar ρ)):Matrix F F ℂ:=
  fun i j=>((volume (D∩E)).toReal⁻¹:ℂ)*⟪orbitCellBasis D hD E hE hEf i.val j.val⁻¹,
    actualOrbitHilbertEquiv ρ D hD hDX hU hdis f⟫_ℂ

def localHaarAverageMatrixL :HaarHilbert (actualHaar ρ)→L[ℂ]Matrix F F ℂ where
  toLinearMap:={
    toFun:=localHaarAverageMatrix D hD E hE hEf F ρ hDX hU hdis
    map_add':=by intro f g;ext i j;simp [localHaarAverageMatrix,inner_add_right,mul_add]
    map_smul':=by intro c f;ext i j;simp [localHaarAverageMatrix,inner_smul_right,mul_assoc,mul_left_comm] }
  cont:=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_const.mul (continuous_const.inner (actualOrbitHilbertEquiv ρ D hD hDX hU hdis).continuous)

def localHaarAverageL :HaarHilbert (actualHaar ρ)→L[ℂ]ActualSchattenCompletion Γ p:=
  (matrixToSchattenL p F).comp (localHaarAverageMatrixL D hD E hE hEf F ρ hDX hU hdis)

lemma localHaarAverage_on_simple (hE0:volume (D∩E)≠0)(q:FiniteCoreSimple (Γ:=Γ) D):
    localHaarAverageL D hD p E hE hEf F ρ hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis q)=
      localTraceAverageL D hD p E hE hEf F hE0 ((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion D hD p):=by
  rw [localTraceAverageL_on_core]
  change (matrixToSchattenL p F) (localHaarAverageMatrix D hD E hE hEf F ρ hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis q))=
    (matrixToSchattenL p F) (localTraceAverageMatrix D hD p E hE hEf F (coreSimpleTraceMap D hD p q))
  congr 1
  ext i j
  exact (coreSimple_Haar_localAverage D hD ρ hDX hU hdis e he q E hE hEf hE0 (Function.Embedding.subtype (fun x=>x∈F)) i j).symm

omit [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ] in
private theorem continuous_pair_agreement {U X Y Z:Type*} [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid X] [Module ℂ X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module ℂ Y] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z]
    (P:U→ₗ[ℂ](X×Y)) (L:X→Z) (A:Y→Z) (hL:Continuous L) (hA:Continuous A)
    (h:∀q,L (P q).1=A (P q).2) {x:X}{y:Y}
    (hxy:(x,y)∈closure (↑(LinearMap.range P):Set (X×Y))):L x=A y:=by
  have hc:IsClosed {z:X×Y|L z.1=A z.2}:=
    isClosed_eq (hL.comp continuous_fst) (hA.comp continuous_snd)
  have hs:(↑(LinearMap.range P):Set (X×Y))⊆{z|L z.1=A z.2}:=by
    rintro _ ⟨q,rfl⟩
    exact h q
  exact closure_minimal hs hc hxy

/-- Any pair in the actual common graph has the same finite average
receiver on both sides. This is the closed continuous agreement needed
for arbitrary bounded Fourier symbols in the restriction argument. -/
theorem commonHaarTrace_localAverage (hE0:volume (D∩E)≠0)(f:HaarHilbert (actualHaar ρ))(T:ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hPair:(f,T)∈actualCommonHaarTrace D hD ρ e he hdis p):
    localHaarAverageL D hD p E hE hEf F ρ hDX hU hdis f=localTraceAverageL D hD p E hE hEf F hE0 T:=by
  let P:=actualHaarTraceSimplePair D hD ρ e he hdis p
  let L:=localHaarAverageL D hD p E hE hEf F ρ hDX hU hdis
  let A:=localTraceAverageL D hD p E hE hEf F hE0
  have hs (q:FiniteCoreSimple (Γ:=Γ) D):L (P q).1=A (P q).2:=localHaarAverage_on_simple D hD p E hE hEf F ρ hDX hU hdis e he hE0 q
  exact continuous_pair_agreement P L A L.continuous A.continuous hs hPair

end Physical
end
end R407
