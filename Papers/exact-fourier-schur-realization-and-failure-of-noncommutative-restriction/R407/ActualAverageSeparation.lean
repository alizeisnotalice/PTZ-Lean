import R407.ActualAmplifiedRestriction
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)]

/-- Identity of the actual local averaged matrix on a cell where the
simple operator has constant matrix coefficients. -/
lemma localTraceAverageMatrix_simple_cell (q:FiniteCoreSimple (Γ:=Γ) D)
    (a:q.val.range)(hpos:volume (coreSimpleCell D q.val a)≠0)(F:Finset Γ):
    localTraceAverageMatrix D hD p (coreSimpleCell D q.val a) (coreSimpleCell_measurable D hD q.val a)
      (coreSimpleCell_finite D hD q.val q.property a) F (coreSimpleTraceMap D hD p q)=matrixOnLabels a.val F:=by
  let E:=coreSimpleCell D q.val a
  let hE:=coreSimpleCell_measurable D hD q.val a
  let hEf:=coreSimpleCell_finite D hD q.val q.property a
  let T:=coreSimpleOp D hD q.val
  have hI:D∩E=E:=inter_eq_right.mpr (coreSimpleCell_sub D q.val a)
  ext i j
  change ⟪normalizedOrbitLocalBasis D hD E hE hEf i.val,T (normalizedOrbitLocalBasis D hD E hE hEf j.val)⟫_ℂ=a.val (i.val,j.val)
  unfold normalizedOrbitLocalBasis
  rw [ContinuousLinearMap.map_smul,inner_smul_left,inner_smul_right,coreSimple_row_inner]
  have hInt:(∫x in ((↑):D→RealMat d)⁻¹' E,q.val x (i.val,j.val)∂orbitDomainMeasure D)=
    ∫x in ((↑):D→RealMat d)⁻¹' E,a.val (i.val,j.val)∂orbitDomainMeasure D:=by
    apply setIntegral_congr_fun (measurable_subtype_coe hE)
    intro x hx
    change q.val x (i.val,j.val)=a.val (i.val,j.val)
    rw [(coreSimpleCell_mem D q.val a x).mp hx |>.1]
  rw [hInt,integral_const,measureReal_def,Measure.restrict_apply_univ,orbitDomain_preimage_measure D hD E]
  let v:=Real.sqrt (volume (D∩E)).toReal
  have hpos':volume (D∩E)≠0:=by rwa [hI]
  have hv0:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hpos' ((measure_mono inter_subset_right).trans_lt hEf).ne
  have hv:0<v:=Real.sqrt_pos.mpr hv0
  have hv2:v^2=(volume (D∩E)).toReal:=Real.sq_sqrt hv0.le
  change (starRingEnd ℂ ((v:ℂ)⁻¹))*((v:ℂ)⁻¹*((volume (D∩E)).toReal•a.val (i.val,j.val)))=_
  rw [show starRingEnd ℂ ((v:ℂ)⁻¹)=((v:ℂ)⁻¹) by simp [Complex.star_def],RCLike.real_smul_eq_coe_mul,←mul_assoc,←mul_assoc]
  have hc:(v:ℂ)⁻¹*(v:ℂ)⁻¹=((volume (D∩E)).toReal:ℂ)⁻¹:=by
    rw [←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_inv]
    congr 1
    rw [←hv2,pow_two,mul_inv]
  rw [hc]
  have hn:((volume (D∩E)).toReal:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hv0.ne'
  change ((volume (D∩E)).toReal:ℂ)⁻¹*((volume (D∩E)).toReal:ℂ)*a.val (i.val,j.val)=_
  rw [inv_mul_cancel₀ hn,one_mul]

/-- Every simple-support partition has a continuous finite-cell average
operator, a true trace-p conditional averaging budget. Null cells are
set to zero and never invoke undefined inverse volume. -/
def partitionCellAvg (q:FiniteCoreSimple (Γ:=Γ) D)(F:Finset Γ)(a:q.val.range):
    ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualSchattenCompletion Γ p:=
  if h:volume (D∩coreSimpleCell D q.val a)≠0 then
    localTraceAverageL D hD p (coreSimpleCell D q.val a) (coreSimpleCell_measurable D hD q.val a)
      (coreSimpleCell_finite D hD q.val q.property a) F h else 0

def partitionAvgMoment (q:FiniteCoreSimple (Γ:=Γ) D)(F:Finset Γ)
    (X:ActualTraceLpCompletion (Γ:=Γ) D hD p):ℝ≥0∞:=
  ∑ a:q.val.range,volume (coreSimpleCell D q.val a)*ENNReal.ofReal (‖partitionCellAvg D hD p q F a X‖^p)

lemma partitionAvgMoment_continuous (q:FiniteCoreSimple (Γ:=Γ) D)(F:Finset Γ):
    Continuous (partitionAvgMoment D hD p q F):=by
  unfold partitionAvgMoment
  apply continuous_finset_sum
  intro a ha
  exact (ENNReal.continuous_const_mul (coreSimpleCell_finite D hD q.val q.property a).ne).comp (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const (by linarith [(Fact.out:(1:ℝ)≤p)])).comp (partitionCellAvg D hD p q F a).continuous.norm))

theorem partitionAvgMoment_budget (q:FiniteCoreSimple (Γ:=Γ) D)(F:Finset Γ)
    (X:ActualTraceLpCompletion (Γ:=Γ) D hD p):
    partitionAvgMoment D hD p q F X≤ENNReal.ofReal (‖X‖^p):=by
  refine UniformSpace.Completion.induction_on X ?_ ?_
  · exact isClosed_le (partitionAvgMoment_continuous D hD p q F)
      (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const (by linarith [(Fact.out:(1:ℝ)≤p)])).comp continuous_norm))
  · intro x
    let S (a:q.val.range):localizedE d:=⟨coreSimpleCell D q.val a,coreSimpleCell_measurable D hD q.val a,coreSimpleCell_finite D hD q.val q.property a⟩
    let A (a:q.val.range):Matrix F F ℂ:=localTraceAverageMatrix D hD p (S a).val (S a).property.1 (S a).property.2 F x
    have hb:=partitionAverage_trace_budget D hD (Function.Embedding.subtype (fun x=>x∈F)) Finset.univ S
      (coreSimpleCell_disjoint D q.val) (coreSimpleCell_sub D q.val) x.val x.property.1 A
      (fun a _ _=>rfl) (Fact.out:(1:ℝ)≤p)
    have hEq:partitionAvgMoment D hD p q F (x:ActualTraceLpCompletion (Γ:=Γ) D hD p)=
      ∑a:q.val.range,volume (S a).val*ENNReal.ofReal ((finiteSchatten p (A a))^p):=by
      unfold partitionAvgMoment
      apply Finset.sum_congr rfl
      intro a ha
      have hI:D∩(S a).val=(S a).val:=inter_eq_right.mpr (coreSimpleCell_sub D q.val a)
      by_cases hz:volume (S a).val=0
      · simp [S] at hz
        simp [S,hz]
      · have hp':volume (D∩coreSimpleCell D q.val a)≠0:=by rw [hI];exact hz
        unfold partitionCellAvg
        rw [dif_pos hp',localTraceAverageL_on_core]
        change _*ENNReal.ofReal (‖matrixToSchattenL p F (A a)‖^p)=_
        rw [matrixToSchattenL_norm]
    rw [hEq,UniformSpace.Completion.norm_coe]
    change _≤ENNReal.ofReal ((actualTracePNorm D hD p x.val)^p)
    rw [actualTracePNorm_pow D hD (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)),ENNReal.ofReal_toReal x.property.2]
    exact hb

theorem partitionAvgMoment_recovers (q:FiniteCoreSimple (Γ:=Γ) D):
    partitionAvgMoment D hD p q (coreFieldLabels D q.val) (actualTraceSimpleCompletionMap D hD p q)=
      ENNReal.ofReal (‖actualTraceSimpleCompletionMap D hD p q‖^p):=by
  let F:=coreFieldLabels D q.val
  let x:=coreSimpleTraceMap D hD p q
  have hp:0<p:=zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)
  change partitionAvgMoment D hD p q F (x:ActualTraceLpCompletion (Γ:=Γ) D hD p)=ENNReal.ofReal (‖(x:ActualTraceLpCompletion (Γ:=Γ) D hD p)‖^p)
  rw [UniformSpace.Completion.norm_coe]
  change _=ENNReal.ofReal ((actualTracePNorm D hD p x.val)^p)
  rw [actualTracePNorm_pow D hD hp,ENNReal.ofReal_toReal x.property.2]
  change _=actualTraceMoment D hD p (coreSimpleOp D hD q.val)
  rw [coreSimpleOp_as_blocks D hD q.val F (coreFieldLabels_mem D q.val)]
  unfold actualTraceMoment
  rw [actual_simpleBlock_traceMoment D hD _ _ _ (coreSimpleCell_disjoint D q.val) _ hp
    (coreSimpleCell_sub D q.val) (coreSimpleCell_finite D hD q.val q.property)]
  unfold partitionAvgMoment
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz:volume (coreSimpleCell D q.val a)=0
  · simp [hz]
  · have hI:D∩coreSimpleCell D q.val a=coreSimpleCell D q.val a:=inter_eq_right.mpr (coreSimpleCell_sub D q.val a)
    have hp':volume (D∩coreSimpleCell D q.val a)≠0:=by rwa [hI]
    unfold partitionCellAvg
    rw [dif_pos hp',localTraceAverageL_on_core]
    change _*ENNReal.ofReal (‖matrixToSchattenL p F (localTraceAverageMatrix D hD p _ _ _ F x)‖^p)=_
    rw [matrixToSchattenL_norm]
    exact congrArg (fun B:Matrix F F ℂ=>volume (coreSimpleCell D q.val a)*ENNReal.ofReal ((finiteSchatten p B)^p))
      (localTraceAverageMatrix_simple_cell D hD p q a hz F)



lemma actualTraceSimpleCompletionMap_denseRange :DenseRange (actualTraceSimpleCompletionMap (Γ:=Γ) D hD p):=by
  have h:DenseRange (coreSimpleTraceMap (Γ:=Γ) D hD p):=traceSimpleRange_dense D hD p
  exact UniformSpace.Completion.denseRange_coe.comp h (UniformSpace.Completion.continuous_coe _)

/-- All actual finite matrix average receivers separate points of the
true, completed trace Lp space. The proof is quantitative: for a nearby
simple y, the finite partition formed from y recovers its full norm and
has contractive budget, with no pointwise-field regularity hypothesis. -/
theorem localTraceAverage_separates (X:ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hzero:∀(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(F:Finset Γ)(hE0:volume (D∩E)≠0),
      localTraceAverageL D hD p E hE hEf F hE0 X=0):X=0:=by
  by_contra hn
  have hX:0<‖X‖:=norm_pos_iff.mpr hn
  obtain ⟨q,hq⟩:=(actualTraceSimpleCompletionMap_denseRange D hD p).exists_dist_lt X (show 0<‖X‖/3 by positivity)
  let Y:=actualTraceSimpleCompletionMap D hD p q
  let F:=coreFieldLabels D q.val
  change dist X Y<‖X‖/3 at hq
  rw [dist_eq_norm] at hq
  have hb:=partitionAvgMoment_budget D hD p q F (X-Y)
  have hEq:partitionAvgMoment D hD p q F (X-Y)=partitionAvgMoment D hD p q F Y:=by
    unfold partitionAvgMoment
    apply Finset.sum_congr rfl
    intro a ha
    have hZ:partitionCellAvg D hD p q F a X=0:=by
      unfold partitionCellAvg
      split
      · exact hzero _ _ _ _ _
      · exact ContinuousLinearMap.zero_apply _
    rw [map_sub,hZ,zero_sub,norm_neg]
  rw [hEq,partitionAvgMoment_recovers] at hb
  have hp:0<p:=zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)
  have hnY:‖Y‖≤‖X-Y‖:=by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)).mp hb
  have hTri:‖X‖≤‖X-Y‖+‖Y‖:=by simpa only [sub_add_cancel] using norm_add_le (X-Y) Y
  linarith

section Graph
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

include hDX hU in
theorem actualCommonHaarTrace_functional (f:HaarHilbert (actualHaar ρ))
    (X Y:ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hx:(f,X)∈actualCommonHaarTrace D hD ρ e he hdis p)
    (hy:(f,Y)∈actualCommonHaarTrace D hD ρ e he hdis p):X=Y:=by
  apply sub_eq_zero.mp
  have hxy:(0,X-Y)∈actualCommonHaarTrace D hD ρ e he hdis p:=by
    simpa only [Prod.mk_sub_mk,sub_self] using (actualCommonHaarTrace D hD ρ e he hdis p).sub_mem hx hy
  apply localTraceAverage_separates D hD p
  intro E hE hEf F hE0
  rw [←commonHaarTrace_localAverage D hD p E hE hEf F ρ hDX hU hdis e he hE0 0 (X-Y) hxy,map_zero]

include hDX hU in
theorem actualFourierExtension_unique (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T S:ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hT:IsActualFourierExtension D hD ρ hdis e he p M hM hC T)
    (hS:IsActualFourierExtension D hD ρ hdis e he p M hM hC S):T=S:=by
  ext X
  refine (actualTraceSimpleCompletionMap_denseRange D hD p).induction_on X
    (isClosed_eq T.continuous S.continuous) ?_
  intro q
  exact actualCommonHaarTrace_functional D hD p ρ hDX hU hdis e he _ _ _ (hT q) (hS q)

variable {K:Type*}[Group K][Fintype K][MeasurableSpace K][MeasurableSingletonClass K]
variable [TopologicalSpace K][DiscreteTopology K][BorelSpace K]
include hDX hU in
theorem ampCommonGraph_functional (f:AmpPhysicalHaar ρ K)(X Y:ActualTraceLpCompletion (Γ:=Γ×K) D hD p)
    (hx:(f,X)∈ampActualCommonGraph D hD ρ hdis e he p)
    (hy:(f,Y)∈ampActualCommonGraph D hD ρ hdis e he p):X=Y:=by
  apply sub_eq_zero.mp
  have hxy:(0,X-Y)∈ampActualCommonGraph D hD ρ hdis e he p:=by
    simpa only [Prod.mk_sub_mk,sub_self] using (ampActualCommonGraph D hD ρ hdis e he p).sub_mem hx hy
  apply localTraceAverage_separates D hD p
  intro E hE hEf F hE0
  rw [←ampCommonGraph_localAverage D hD ρ hDX hU hdis e he p E hE hEf F hE0 0 (X-Y) hxy,map_zero]

include hDX hU in
theorem ampActualFourierExtension_unique (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T S:ActualTraceLpCompletion (Γ:=Γ×K) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×K) D hD p)
    (hT:IsAmpActualFourierExtension D hD ρ hdis e he p M hM hC T)
    (hS:IsAmpActualFourierExtension D hD ρ hdis e he p M hM hC S):T=S:=by
  ext X
  refine (actualTraceSimpleCompletionMap_denseRange (Γ:=Γ×K) D hD p).induction_on X
    (isClosed_eq T.continuous S.continuous) ?_
  intro q
  exact ampCommonGraph_functional D hD p ρ hDX hU hdis e he _ _ _ (hT q) (hS q)

end Graph
end
end R407
