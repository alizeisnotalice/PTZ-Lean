import R407.ActualTraceTracial
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

local instance : MeasurableMul Γ := ⟨fun _=>measurable_of_countable _,fun _=>measurable_of_countable _⟩

def orbitRMap (r:Γ) (p:(D×Γ)×Γ) : (D×Γ)×Γ := (p.1,r⁻¹*p.2)
include hD in
lemma orbitRMap_preserving (r:Γ) :
    MeasurePreserving (orbitRMap D r) (orbitProductMeasure (Γ:=Γ) D) (orbitProductMeasure (Γ:=Γ) D) :=
  by
    letI:=orbitDomain_sigmaFinite D hD
    exact (MeasurePreserving.id ((orbitDomainMeasure D).prod (Measure.count:Measure Γ))).prod
      (measurePreserving_mul_left Measure.count r⁻¹)

def orbitRShift (r:Γ) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  (Lp.compMeasurePreservingₗᵢ ℂ (orbitRMap D r) (orbitRMap_preserving D hD r) (p:=2) (E:=ℂ)).toContinuousLinearMap

lemma orbitRShift_ae (r:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitRShift D hD r f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>f (orbitRMap D r p) :=
  Lp.coeFn_compMeasurePreserving _ (orbitRMap_preserving D hD r)

lemma orbitRShift_one : orbitRShift D hD (1:Γ)=1 := by
  ext f
  filter_upwards [orbitRShift_ae D hD (1:Γ) f] with p hp
  change orbitRShift D hD (1:Γ) f p=f p
  rw [hp]
  simp [orbitRMap]

lemma orbitRShift_mul (r s:Γ) : orbitRShift D hD (r*s)=orbitRShift D hD r*orbitRShift D hD s := by
  ext f
  have h3:=(orbitRMap_preserving D hD r).quasiMeasurePreserving.ae (orbitRShift_ae D hD s f)
  filter_upwards [orbitRShift_ae D hD (r*s) f,orbitRShift_ae D hD r (orbitRShift D hD s f),h3] with p h1 h2 h3
  change orbitRShift D hD (r*s) f p=orbitRShift D hD r (orbitRShift D hD s f) p
  rw [h1,h2,h3]
  simp [orbitRMap,mul_assoc]

lemma orbitRShift_star (r:Γ) : star (orbitRShift D hD r)=orbitRShift D hD r⁻¹ := by
  have hnorm : ∀ f:orbitHilbert (Γ:=Γ) D,‖orbitRShift D hD r f‖=‖f‖ :=
    fun f=>(Lp.compMeasurePreservingₗᵢ ℂ (orbitRMap D r) (orbitRMap_preserving D hD r) (p:=2) (E:=ℂ)).norm_map f
  have hA:star (orbitRShift D hD r)*orbitRShift D hD r=1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (orbitRShift D hD r)).mp hnorm
  have hB:orbitRShift D hD r*orbitRShift D hD r⁻¹=1 := by rw [←orbitRShift_mul,mul_inv_cancel,orbitRShift_one]
  calc star (orbitRShift D hD r)=star (orbitRShift D hD r)*1:=by rw [mul_one]
    _=star (orbitRShift D hD r)*(orbitRShift D hD r*orbitRShift D hD r⁻¹):=by rw [hB]
    _=(star (orbitRShift D hD r)*orbitRShift D hD r)*orbitRShift D hD r⁻¹:=by rw [mul_assoc]
    _=orbitRShift D hD r⁻¹:=by rw [hA,one_mul]

lemma orbitRShift_commutes_diag (r:Γ) (a:D×Γ→ℂ) (ha:Measurable a) {C:ℝ} (hC:∀p,‖a p‖≤C) :
    (orbitRShift D hD r).comp (orbitDiagonal D a ha hC)=(orbitDiagonal D a ha hC).comp (orbitRShift D hD r) := by
  ext f
  have h1:=(orbitRMap_preserving D hD r).quasiMeasurePreserving.ae (orbitDiagonal_ae D a ha hC f)
  filter_upwards [h1,orbitRShift_ae D hD r (orbitDiagonal D a ha hC f),
    orbitDiagonal_ae D a ha hC (orbitRShift D hD r f),orbitRShift_ae D hD r f] with p hp1 hp2 hp3 hp4
  change orbitRShift D hD r (orbitDiagonal D a ha hC f) p=orbitDiagonal D a ha hC (orbitRShift D hD r f) p
  rw [hp2,hp1,hp3,hp4]
  rfl

lemma orbitRShift_commutes_shift (r g:Γ) :
    (orbitRShift D hD r).comp (orbitShiftOp D hD g)=(orbitShiftOp D hD g).comp (orbitRShift D hD r) := by
  ext f
  have h1:=(orbitRMap_preserving D hD r).quasiMeasurePreserving.ae (orbitShiftOp_ae D hD g f)
  have h2:=(orbitShiftMap_preserving D hD g).quasiMeasurePreserving.ae (orbitRShift_ae D hD r f)
  filter_upwards [h1,h2,orbitRShift_ae D hD r (orbitShiftOp D hD g f),orbitShiftOp_ae D hD g (orbitRShift D hD r f)] with p hp1 hp2 hp3 hp4
  change orbitRShift D hD r (orbitShiftOp D hD g f) p=orbitShiftOp D hD g (orbitRShift D hD r f) p
  rw [hp3,hp1,hp4,hp2]
  rfl

theorem orbitRShift_mem_center (r:Γ) :
    orbitRShift D hD r∈Set.centralizer (tensorUnitSet (Γ:=Γ) D hD) := by
  apply Set.mem_centralizer_iff.mpr
  rintro _ ⟨a,ha,C,hC0,hCa,t,s,rfl⟩
  change (orbitMatrixUnit D hD a ha hC0 hCa t s).comp (orbitRShift D hD r)=
    (orbitRShift D hD r).comp (orbitMatrixUnit D hD a ha hC0 hCa t s)
  unfold orbitMatrixUnit
  rw [ContinuousLinearMap.comp_assoc,←orbitRShift_commutes_shift D hD,
    ←ContinuousLinearMap.comp_assoc,←orbitRShift_commutes_diag D hD,
    ContinuousLinearMap.comp_assoc]

include hD in
lemma orbitRShift_slice_ae (r t q:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    orbitSlice D (orbitRShift D hD r f) t q=ᵐ[orbitDomainMeasure D] orbitSlice D f t (r⁻¹*q) := by
  letI := orbitDomain_sigmaFinite D hD
  have h := (counted_ae_eq ((orbitDomainMeasure D).prod (Measure.count:Measure Γ))
    (Lp.stronglyMeasurable (orbitRShift D hD r f)).measurable
    ((Lp.stronglyMeasurable f).measurable.comp (orbitRMap_preserving D hD r).measurable)).mp
    (orbitRShift_ae D hD r f) q
  have hm1:Measurable (fun p:D×Γ=>orbitRShift D hD r f (p,q)):=
    (Lp.stronglyMeasurable (orbitRShift D hD r f)).measurable.comp measurable_prodMk_right
  have hm2:Measurable (fun p:D×Γ=>f (p,r⁻¹*q)):=(Lp.stronglyMeasurable f).measurable.comp measurable_prodMk_right
  exact (counted_ae_eq (orbitDomainMeasure D) hm1 hm2).mp h t

lemma localizedTrace_square_zero_local (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hZero:localizedTraceWeight D hD (star T*T)=0)
    (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:(volume:Measure (RealMat d)) E<∞) (s:Γ) :
    T (orbitLocalBasis D hD E hE hEf s)=0 := by
  let v:=orbitLocalBasis D hD E hE hEf s
  let J:localizedE d→Finset Γ→ℝ≥0∞:=fun S F=>∑t∈F, ENNReal.ofReal (Complex.re ⟪
    orbitLocalBasis D hD S.val S.property.1 S.property.2 t,
      (star T*T) (orbitLocalBasis D hD S.val S.property.1 S.property.2 t)⟫_ℂ)
  let S:localizedE d:=⟨E,hE,hEf⟩
  have hle:J S {s}≤⨆W,⨆G,J W G:=(le_iSup (J S) {s}).trans (le_iSup (fun W=>⨆G,J W G) S)
  change J S {s}≤localizedTraceWeight D hD (star T*T) at hle
  rw [hZero] at hle
  have hnorm:Complex.re ⟪v,(star T*T) v⟫_ℂ=‖T v‖^2 := by
    change Complex.re ⟪v,ContinuousLinearMap.adjoint T (T v)⟫_ℂ=_
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    change Complex.re ((↑(‖T v‖:ℝ):ℂ)^(2:ℕ))=_
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  simp only [J,S,Finset.sum_singleton] at hle
  change ENNReal.ofReal (Complex.re ⟪v,(star T*T) v⟫_ℂ)≤0 at hle
  rw [hnorm] at hle
  have hz:ENNReal.ofReal (‖T v‖^2)=0:=le_antisymm hle (zero_le _)
  exact norm_eq_zero.mp (by nlinarith [ENNReal.ofReal_eq_zero.mp hz])

/-- Faithfulness of the concrete localized trace on squares of all actual
spatial VN operators, using all measurable finite localization sets and
the independent multiplicity shifts. This does not assume a pointwise
measurable operator decomposition. -/
theorem localizedTraceWeight_faithful (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hZero:localizedTraceWeight D hD (star T*T)=0) : T=0 := by
  letI := orbitDomain_sigmaFinite D hD
  have hB:star T=0 := by
    apply ContinuousLinearMap.ext
    intro g
    let f:=star T g
    have hSlice (t r:Γ):orbitSlice D f t r=ᵐ[orbitDomainMeasure D] 0 := by
      apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      · intro A hA hAf
        let S:Set (RealMat d):=((↑):D→RealMat d) '' A
        have hS:MeasurableSet S:=(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hA
        have hSf:volume S<∞:=by rw [←(MeasurableEmbedding.subtype_coe hD).comap_apply];exact hAf
        have hpre:((↑):D→RealMat d)⁻¹' S=A:=preimage_image_eq _ Subtype.val_injective
        have hInt:=orbitSlice_integrableOn D hD S hS hSf t (orbitRShift D hD r⁻¹ f)
        rw [hpre] at hInt
        have heq:=orbitRShift_slice_ae D hD r⁻¹ t 1 f
        simp only [inv_inv,mul_one] at heq
        exact hInt.congr (ae_restrict_of_ae heq)
      · intro A hA hAf
        let S:Set (RealMat d):=((↑):D→RealMat d) '' A
        have hS:MeasurableSet S:=(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hA
        have hSf:volume S<∞:=by rw [←(MeasurableEmbedding.subtype_coe hD).comap_apply];exact hAf
        have hpre:((↑):D→RealMat d)⁻¹' S=A:=preimage_image_eq _ Subtype.val_injective
        let v:=orbitLocalBasis D hD S hS hSf t
        have hTv:T v=0:=localizedTrace_square_zero_local D hD T hZero S hS hSf t
        have hComm:orbitRShift D hD r*T=T*orbitRShift D hD r:=(Set.mem_centralizer_iff.mp hT) _
          (orbitRShift_mem_center D hD r)
        have hcv:=congrArg (fun A:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>A v) hComm
        change orbitRShift D hD r (T v)=T (orbitRShift D hD r v) at hcv
        rw [hTv,map_zero] at hcv
        have hInner:⟪orbitRShift D hD r v,f⟫_ℂ=0 := by
          change ⟪orbitRShift D hD r v,ContinuousLinearMap.adjoint T g⟫_ℂ=0
          rw [ContinuousLinearMap.adjoint_inner_right,←hcv,inner_zero_left]
        have hrAdj:=orbitRShift_star D hD r⁻¹
        rw [inv_inv] at hrAdj
        have hInner':⟪v,orbitRShift D hD r⁻¹ f⟫_ℂ=0 := by
          rw [←ContinuousLinearMap.adjoint_inner_left,show ContinuousLinearMap.adjoint (orbitRShift D hD r⁻¹)=orbitRShift D hD r from hrAdj]
          exact hInner
        have hI:=orbitLocalBasis_inner D hD S hS hSf t (orbitRShift D hD r⁻¹ f)
        change ⟪v,orbitRShift D hD r⁻¹ f⟫_ℂ=∫x in ((↑):D→RealMat d)⁻¹' S,orbitSlice D (orbitRShift D hD r⁻¹ f) t 1 x ∂orbitDomainMeasure D at hI
        rw [hInner',hpre] at hI
        have heq:=orbitRShift_slice_ae D hD r⁻¹ t 1 f
        simp only [inv_inv,mul_one] at heq
        exact (integral_congr_ae (ae_restrict_of_ae heq)).symm.trans hI.symm
    apply Lp.ext
    have hAll:(f:((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D] 0 := by
      apply (counted_ae_eq ((orbitDomainMeasure D).prod (Measure.count:Measure Γ))
        (Lp.stronglyMeasurable f).measurable measurable_const).mpr
      intro r
      apply (counted_ae_eq (orbitDomainMeasure D)
        ((Lp.stronglyMeasurable f).measurable.comp measurable_prodMk_right) measurable_const).mpr
      exact fun t=>hSlice t r
    exact hAll.trans (Lp.coeFn_zero ℂ 2 _).symm
  have he:=congrArg star hB
  simpa only [star_star,star_zero] using he

end
end R407
