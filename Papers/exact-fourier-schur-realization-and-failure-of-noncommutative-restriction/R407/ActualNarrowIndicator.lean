import R407.ActualProductDilation
import R407.ActualHomogeneousDomain
import R407.ActualIndicatorCoreReceiver
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Pointwise
noncomputable section
open Classical
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 360000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

def narrowCell (r:ℝ)(E:Set (RealMat d)):Set (RealMat d):=r⁻¹•E
lemma narrowCell_mem {r:ℝ}(hr:0<r)(E:Set (RealMat d))(x:RealMat d):x∈narrowCell r E↔r•x∈E:=by
  unfold narrowCell
  rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'),inv_inv]
lemma narrowCell_measurable {r:ℝ}(hr:0<r){E:Set (RealMat d)}(hE:MeasurableSet E):MeasurableSet (narrowCell r E):=by
  have he:narrowCell r E=(fun x:RealMat d=>r•x)⁻¹' E:=by ext x;exact narrowCell_mem hr E x
  rw [he]
  exact (continuous_const_smul r).measurable hE
lemma narrowCell_measure {r:ℝ}(hr:0<r)(E:Set (RealMat d)):
    volume (narrowCell r E)=ENNReal.ofReal ((scaleVol d r)⁻¹)*volume E:=by
  unfold narrowCell
  rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr.le)]
  change ENNReal.ofReal (scaleVol d r⁻¹)*volume E=_
  rw [scaleVol_inv]
lemma narrowCell_finite {r:ℝ}(hr:0<r){E:Set (RealMat d)}(hEf:volume E<∞):volume (narrowCell r E)<∞:=by
  rw [narrowCell_measure hr]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEf
lemma narrowCell_positive {r:ℝ}(hr:0<r){E:Set (RealMat d)}(hE0:volume E≠0):volume (narrowCell r E)≠0:=by
  rw [narrowCell_measure hr]
  exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (scaleVol_pos hr))) hE0
lemma narrowCell_subset {r:ℝ}(hr:0<r){E:Set (RealMat d)}(hED:E⊆D)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D):narrowCell r E⊆D:=
  fun x hx=>(hHom r hr x).mp (hED ((narrowCell_mem hr E x).mp hx))

include hD in
lemma scaleRestrict_QMP {r:ℝ}(hr:0<r)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D):
    QuasiMeasurePreserving (fun x:RealMat d=>r•x) (volume.restrict D) (volume.restrict D):=by
  refine ⟨(continuous_const_smul r).measurable,?_⟩
  have he:(fun x:RealMat d=>r•x)⁻¹' D=D:=by ext x;exact hHom r hr x
  rw [←he,←Measure.restrict_map (continuous_const_smul r).measurable hD,scaleMap_volume hr,Measure.restrict_smul]
  rw [he]
  exact Measure.smul_absolutelyContinuous

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
lemma haarNarrow_field_ae (r:ℝ)(hr:0<r)(f:HaarHilbert (actualHaar ρ))(t s:Γ):
    (fun x=>actualHaarField ρ (haarNarrow ρ r hr f) x t s)=ᵐ[volume] fun x=>actualHaarField ρ f (r•x) t s:=by
  change (fun x=>partialCoefficients d (actualHaarToProduct ρ (haarNarrow ρ r hr f)) (t*s⁻¹) (realDualAct ρ t x))=ᵐ[volume]
    fun x=>partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹) (realDualAct ρ t (r•x))
  rw [haarNarrow_coeff]
  have h:=(betaAct_measurePreserving (ρ t)).quasiMeasurePreserving.ae
    (matRawScale_ae r hr (partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹)))
  filter_upwards [h] with x hx
  change matRawScale r hr (partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹)) (realDualAct ρ t x)=
    partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹) (r•realDualAct ρ t x) at hx
  rw [hx]
  congr 1
  have h1:matrixAction (dualRep ρ) t x=realDualAct ρ t x:=dualRep_act_eq ρ t x
  have h2:matrixAction (dualRep ρ) t (r•x)=realDualAct ρ t (r•x):=dualRep_act_eq ρ t (r•x)
  rw [←h1,←h2]
  exact (matrixAction_smul (dualRep ρ) t r x).symm

variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

/-- Physical narrowing sends every genuine constant matrix cell on a
homogeneous measurable transversal to its enlarged frequency cell. -/
theorem haarNarrow_indicator (r:ℝ)(hr:0<r)(E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(F:Finset Γ)(A:Matrix F F ℂ):
    haarNarrow ρ r hr (actualHaarCoreMap ρ D hD e he hdis (indicatorMatrixCore D hD E hE hEf F A))=
      actualHaarCoreMap ρ D hD e he hdis (indicatorMatrixCore D hD (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F A):=by
  let q:=indicatorMatrixCore D hD E hE hEf F A
  let q':=indicatorMatrixCore D hD (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F A
  let f:=actualHaarCoreVector ρ D hD e he hdis q
  apply actualHaarField_injective_ae ρ D hdis
  intro t s
  have h1:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D)) (haarNarrow_field_ae ρ r hr f t s)
  have h2:=(scaleRestrict_QMP D hD hr hHom).ae (actualHaarCoreVector_spec ρ D hD e he hdis q t s)
  filter_upwards [h1,h2,actualHaarCoreVector_spec ρ D hD e he hdis q' t s,ae_restrict_mem hD] with x hx1 hx2 hx3 hx
  change actualHaarField ρ (haarNarrow ρ r hr f) x t s=actualHaarField ρ (actualHaarCoreVector ρ D hD e he hdis q') x t s
  rw [hx1,hx2,hx3]
  have hxr:r•x∈D:=(hHom r hr x).mpr hx
  unfold coreRawField
  rw [dif_pos hxr,dif_pos hx]
  unfold q q'
  rw [indicatorMatrixCore_apply,indicatorMatrixCore_apply]
  rw [narrowCell_mem hr E x]

end
end R407
