import R407.ActualHaarAverageBound
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(F:Finset Γ)

include hD in
lemma orbitDomain_preimage_measure:orbitDomainMeasure D (((↑):D→RealMat d)⁻¹' E)=volume (D∩E):=by
  unfold orbitDomainMeasure
  rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨y.property,hy⟩
  · intro hx;exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩

def indicatorMatrixCore (A:Matrix F F ℂ):FiniteCoreSimple (Γ:=Γ) D:=
  finiteSimpleIndicator D (((↑):D→RealMat d)⁻¹' E) (measurable_subtype_coe hE)
    (by rw [orbitDomain_preimage_measure D hD E];exact (measure_mono inter_subset_right).trans_lt hEf) (matrixToCore F A)
lemma indicatorMatrixCore_apply (A:Matrix F F ℂ)(x:D):
    (indicatorMatrixCore D hD E hE hEf F A).val x=if x.val∈E then matrixToCore F A else 0:=by
  unfold indicatorMatrixCore finiteSimpleIndicator
  simp [SimpleFunc.coe_piecewise,Set.indicator_apply]

variable (p:ℝ)[Fact (1≤p)]
lemma indicatorMatrixCore_trace_norm (A:Matrix F F ℂ):
    ‖coreSimpleTraceMap D hD p (indicatorMatrixCore D hD E hE hEf F A)‖=
      finiteSchatten p A*(volume (D∩E)).toReal^(1/p):=by
  rw [←coreSimpleMaps_norm D hD p]
  unfold indicatorMatrixCore
  have hp0:schattenLpExponent p≠0:=ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p))
  have hpt:schattenLpExponent p≠∞:=ENNReal.ofReal_ne_top
  rw [fieldMap_simpleIndicator D p _ _ _ _,norm_indicatorConstLp hp0 hpt,
    coreValueCompletion_norm,matrixToCore_norm (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)),measureReal_def,orbitDomain_preimage_measure D hD E,
    show (schattenLpExponent p).toReal=p from ENNReal.toReal_ofReal (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)).le]
  rfl

lemma sparseSchur_indicatorMatrixCore (m:Γ→ℂ)(A:Matrix F F ℂ):
    sparseSchurSimple D m (indicatorMatrixCore D hD E hE hEf F A)=indicatorMatrixCore D hD E hE hEf F (finiteLabelSchur m F A):=by
  apply Subtype.ext
  apply SimpleFunc.ext
  intro x
  change coreSchur m ((indicatorMatrixCore D hD E hE hEf F A).val x)=(indicatorMatrixCore D hD E hE hEf F (finiteLabelSchur m F A)).val x
  rw [indicatorMatrixCore_apply,indicatorMatrixCore_apply]
  by_cases hx:x.val∈E
  · rw [if_pos hx,if_pos hx,matrixToCore_schur]
  · rw [if_neg hx,if_neg hx]
    ext z;simp

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

/-- Testing the actual Haar average on its own constant finite matrix
cell recovers the literal matrix exactly, with all normalizations. -/
theorem localHaarAverage_indicatorMatrix (hE0:volume (D∩E)≠0)(A:Matrix F F ℂ):
    localHaarAverageL D hD p E hE hEf F ρ hDX hU hdis
      (actualHaarCoreMap ρ D hD e he hdis (indicatorMatrixCore D hD E hE hEf F A))=matrixToSchattenL p F A:=by
  change matrixToSchattenL p F (localHaarAverageMatrix D hD E hE hEf F ρ hDX hU hdis
    (actualHaarCoreMap ρ D hD e he hdis (indicatorMatrixCore D hD E hE hEf F A)))=_
  congr 1
  ext i j
  unfold localHaarAverageMatrix
  rw [coreSimple_Haar_cell_inner D hD ρ hDX hU hdis e he]
  have hInt:(∫ x in ((↑):D→RealMat d)⁻¹' E,(indicatorMatrixCore D hD E hE hEf F A).val x (i.val,j.val) ∂orbitDomainMeasure D)=
      ∫ x in ((↑):D→RealMat d)⁻¹' E,A i j ∂orbitDomainMeasure D:=by
    apply setIntegral_congr_fun (measurable_subtype_coe hE)
    intro x hx
    change (indicatorMatrixCore D hD E hE hEf F A).val x (i.val,j.val)=A i j
    have hx':x.val∈E:=hx
    rw [indicatorMatrixCore_apply,if_pos hx',matrixToCore_on]
  rw [hInt,integral_const,measureReal_def,Measure.restrict_apply_univ,orbitDomain_preimage_measure D hD E]
  have hz:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  rw [RCLike.real_smul_eq_coe_mul,←mul_assoc]
  have hc:((volume (D∩E)).toReal:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hz.ne'
  change ((volume (D∩E)).toReal:ℂ)⁻¹*((volume (D∩E)).toReal:ℂ)*A i j=A i j
  rw [inv_mul_cancel₀ hc,one_mul]
end
end R407
