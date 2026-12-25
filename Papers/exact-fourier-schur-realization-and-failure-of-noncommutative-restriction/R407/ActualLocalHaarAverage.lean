import R407.ActualHaarOrbitField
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

def orbitCellSet (E:Set (RealMat d))(t r:Γ):Set ((D×Γ)×Γ):=((((↑):D→RealMat d)⁻¹' E)×ˢ{t})×ˢ{r}
lemma orbitCellSet_measurable {E:Set (RealMat d)}(hE:MeasurableSet E)(t r:Γ):MeasurableSet (orbitCellSet D E t r):=
  ((measurable_subtype_coe hE).prod (measurableSet_singleton t)).prod (measurableSet_singleton r)
include hD in
lemma orbitCellSet_measure (E:Set (RealMat d))(t r:Γ):orbitProductMeasure (Γ:=Γ) D (orbitCellSet D E t r)=volume (D∩E):=by
  unfold orbitProductMeasure orbitCellSet
  rw [Measure.prod_prod,Measure.prod_prod,Measure.count_singleton,Measure.count_singleton,mul_one,mul_one]
  unfold orbitDomainMeasure
  rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨y.property,hy⟩
  · intro hx;exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
def orbitCellBasis (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t r:Γ):orbitHilbert (Γ:=Γ) D:=
  indicatorConstLp 2 (orbitCellSet_measurable D hE t r) (by rw [orbitCellSet_measure D hD E t r];exact ((measure_mono inter_subset_right).trans_lt hEf).ne) 1
lemma orbitCellBasis_ae (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t r:Γ):
    (orbitCellBasis D hD E hE hEf t r:((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      (orbitCellSet D E t r).indicator (fun _=>1):=indicatorConstLp_coeFn

include hD in
lemma orbitCellIntegral_eq (E:Set (RealMat d))(hE:MeasurableSet E)(t r:Γ)(b:D→ℂ)(hb:Measurable b):
    (∫ p:((D×Γ)×Γ),if p.1.1.val∈E∧p.1.2=t∧p.2=r then b p.1.1 else 0 ∂orbitProductMeasure D)=
      ∫ x in ((↑):D→RealMat d)⁻¹' E,b x ∂orbitDomainMeasure D:=by
  letI:SigmaFinite (orbitDomainMeasure D):=by
    unfold orbitDomainMeasure
    refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
    · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
    · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]
  have he:(fun p:((D×Γ)×Γ)=>if p.1.1.val∈E∧p.1.2=t∧p.2=r then b p.1.1 else 0)=
    (orbitCellSet D E t r).indicator (fun p=>b p.1.1):=by
    funext p
    unfold orbitCellSet
    by_cases hx:p.1.1.val∈E <;> by_cases ht:p.1.2=t <;> by_cases hr:p.2=r <;> simp [hx,ht,hr]
  rw [he,integral_indicator (orbitCellSet_measurable D hE t r)]
  unfold orbitProductMeasure orbitCellSet
  rw [←Measure.prod_restrict,←Measure.prod_restrict,
    Measure.restrict_singleton,Measure.restrict_singleton,Measure.count_singleton,Measure.count_singleton,one_smul,one_smul,
    Measure.prod_dirac,Measure.prod_dirac]
  let μ0:Measure D:=(orbitDomainMeasure D).restrict (((↑):D→RealMat d) ⁻¹' E)
  let μ1:Measure (D×Γ):=Measure.map (fun x:D=>(x,t)) μ0
  calc
    _=∫ z:D×Γ,b z.1 ∂μ1:=integral_map (μ:=μ1) (f:=fun p:((D×Γ)×Γ)=>b p.1.1)
      ((show Measurable (fun z:D×Γ=>(z,r)) from measurable_id.prodMk measurable_const).aemeasurable)
      (show AEStronglyMeasurable (fun p:((D×Γ)×Γ)=>b p.1.1) _ from (hb.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable)
    _=_:=integral_map (μ:=μ0) (f:=fun z:D×Γ=>b z.1)
      (show Measurable (fun x:D=>(x,t)) from measurable_id.prodMk measurable_const).aemeasurable
      (show AEStronglyMeasurable (fun z:D×Γ=>b z.1) _ from (hb.comp measurable_fst).aestronglyMeasurable)

lemma coreSimple_row_inner (q:CoreSimpleFn (Γ:=Γ) D)(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t s:Γ):
    ⟪orbitLocalBasis D hD E hE hEf t,coreSimpleOp D hD q (orbitLocalBasis D hD E hE hEf s)⟫_ℂ=
      ∫ x in ((↑):D→RealMat d)⁻¹' E,q x (t,s) ∂orbitDomainMeasure D:=by
  rw [L2.inner_def]
  have hEq:(∫p,⟪orbitLocalBasis D hD E hE hEf t p,coreSimpleOp D hD q (orbitLocalBasis D hD E hE hEf s) p⟫_ℂ
      ∂orbitProductMeasure D)=∫p:((D×Γ)×Γ),if p.1.1.val∈E∧p.1.2=t∧p.2=1 then q p.1.1 (t,s) else 0 ∂orbitProductMeasure D:=by
    apply integral_congr_ae
    filter_upwards [orbitLocalBasis_ae D hD E hE hEf t,coreSimpleOp_localBasis_ae D hD q E hE hEf s] with p hp hq
    rw [hp,hq]
    unfold localizedBasisSet
    by_cases hx:p.1.1.val∈E <;> by_cases ht:p.1.2=t <;> by_cases hr:p.2=1 <;> simp [hx,ht,hr]
  rw [hEq]
  exact orbitCellIntegral_eq D hD E hE t 1 (fun x=>q x (t,s)) (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using (q.map (fun a:Γ×Γ→₀ℂ=>a (t,s))).measurable)

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

lemma coreSimple_Haar_cell_inner (q:FiniteCoreSimple (Γ:=Γ) D)(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(t s:Γ):
    ⟪orbitCellBasis D hD E hE hEf t s⁻¹,
      actualOrbitHilbertEquiv ρ D hD hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis q)⟫_ℂ=
      ∫ x in ((↑):D→RealMat d)⁻¹' E,q.val x (t,s) ∂orbitDomainMeasure D:=by
  rw [L2.inner_def]
  have hEq:(∫p,⟪orbitCellBasis D hD E hE hEf t s⁻¹ p,
      actualOrbitHilbertEquiv ρ D hD hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis q) p⟫_ℂ
      ∂orbitProductMeasure D)=∫p:((D×Γ)×Γ),if p.1.1.val∈E∧p.1.2=t∧p.2=s⁻¹ then q.val p.1.1 (t,s) else 0∂orbitProductMeasure D:=by
    apply integral_congr_ae
    filter_upwards [orbitCellBasis_ae D hD E hE hEf t s⁻¹,actualOrbitField_on_simple D hD ρ hDX hU hdis e he q] with p hp hq
    rw [hp,hq]
    unfold orbitCellSet
    by_cases hx:p.1.1.val∈E <;> by_cases ht:p.1.2=t <;> by_cases hr:p.2=s⁻¹ <;> simp [hx,ht,hr]
  rw [hEq]
  exact orbitCellIntegral_eq D hD E hE t s⁻¹ (fun x=>q.val x (t,s)) (by simpa only [SimpleFunc.coe_map,Function.comp_apply] using (q.val.map (fun a:Γ×Γ→₀ℂ=>a (t,s))).measurable)

/-- Actual continuous Haar coefficient receiver equals genuine local
matrix averaging on every sparse common-core input. -/
lemma coreSimple_Haar_localAverage (q:FiniteCoreSimple (Γ:=Γ) D)(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)
    (hE0:volume (D∩E)≠0){I:Type*}(ι:I↪Γ)(i j:I):
    localAverageCompression D hD E hE hEf ι (coreSimpleOp D hD q.val) i j=
      ((volume (D∩E)).toReal⁻¹:ℂ)*⟪orbitCellBasis D hD E hE hEf (ι i) (ι j)⁻¹,
        actualOrbitHilbertEquiv ρ D hD hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis q)⟫_ℂ:=by
  let T:=coreSimpleOp D hD q.val
  change ⟪normalizedOrbitLocalBasis D hD E hE hEf (ι i),T (normalizedOrbitLocalBasis D hD E hE hEf (ι j))⟫_ℂ=_
  unfold normalizedOrbitLocalBasis
  rw [ContinuousLinearMap.map_smul,inner_smul_left,inner_smul_right,
    coreSimple_row_inner,coreSimple_Haar_cell_inner]
  have hvol:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  let a:=Real.sqrt (volume (D∩E)).toReal
  have ha:0<a:=Real.sqrt_pos.mpr hvol
  have ha2:a^2=(volume (D∩E)).toReal:=Real.sq_sqrt hvol.le
  change (starRingEnd ℂ ((a:ℂ)⁻¹))*((a:ℂ)⁻¹*_) = ((volume (D∩E)).toReal:ℂ)⁻¹*_
  rw [show starRingEnd ℂ ((a:ℂ)⁻¹)=((a:ℂ)⁻¹) by simp [Complex.star_def],←mul_assoc]
  have hC:(a:ℂ)⁻¹*(a:ℂ)⁻¹=((volume (D∩E)).toReal:ℂ)⁻¹:=by
    rw [←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_inv]
    congr 1
    rw [←ha2,pow_two,mul_inv]
  rw [hC]
end
end R407
