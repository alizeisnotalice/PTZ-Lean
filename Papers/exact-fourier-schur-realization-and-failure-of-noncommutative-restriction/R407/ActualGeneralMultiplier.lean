import R407.ActualNarrowIndicator
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

/-- Literal physical Haar coefficient multiplication by an arbitrary bounded
measurable symbol on the actual semidirect product. -/
def haarGeneralMul (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C):
    HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ):=
  (actualHaarToProduct ρ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((boundedMulOp M hM hC).comp (actualHaarToProduct ρ).toContinuousLinearEquiv.toContinuousLinearMap)
lemma haarGeneralMul_coords (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (f:HaarHilbert (actualHaar ρ)):
    actualHaarToProduct ρ (haarGeneralMul ρ M hM hC f)=boundedMulOp M hM hC (actualHaarToProduct ρ f):=
  (actualHaarToProduct ρ).apply_symm_apply _
def rescaledSymbol (r:ℝ)(M:RealMat d×Γ→ℂ):RealMat d×Γ→ℂ:=M∘scaleProduct r

lemma boundedMulOp_productScale (r:ℝ)(hr:0<r)(M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (f:PhysicalProductL2 Γ d):
    boundedMulOp M hM hC (productRawScale r⁻¹ (inv_pos.mpr hr) f)=
      productRawScale r⁻¹ (inv_pos.mpr hr) (boundedMulOp (rescaledSymbol r M) (hM.comp (scaleProduct_measurable r)) (fun z=>hC _) f):=by
  let hri:=inv_pos.mpr hr
  let b:=boundedMulOp (rescaledSymbol r M) (hM.comp (scaleProduct_measurable r)) (fun z=>hC _) f
  apply Lp.ext
  filter_upwards [boundedMulOp_ae M hM hC (productRawScale r⁻¹ hri f),productRawScale_ae r⁻¹ hri f,
    productRawScale_ae r⁻¹ hri b,(scaleProduct_QMP (Γ:=Γ) (d:=d) hri).ae
      (boundedMulOp_ae (rescaledSymbol r M) (hM.comp (scaleProduct_measurable r)) (fun z=>hC _) f)] with z h1 h2 h3 h4
  change boundedMulOp M hM hC (productRawScale r⁻¹ hri f) z=productRawScale r⁻¹ hri b z
  rw [h1,h2,h3]
  change _=boundedMulOp (rescaledSymbol r M) _ _ f (scaleProduct r⁻¹ z)
  rw [h4]
  congr 2
  change z=(r•(r⁻¹•z.1),z.2)
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

/-- Actual covariance for all physical L² vectors and arbitrary measurable
bounded M, not merely a formal kernel. -/
theorem haarGeneralMul_narrow (r:ℝ)(hr:0<r)(M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (f:HaarHilbert (actualHaar ρ)):
    haarGeneralMul ρ M hM hC (haarNarrow ρ r hr f)=
      haarNarrow ρ r hr (haarGeneralMul ρ (rescaledSymbol r M) (hM.comp (scaleProduct_measurable r)) (fun z=>hC _) f):=by
  apply (actualHaarToProduct ρ).injective
  rw [haarGeneralMul_coords,haarNarrow_coords,haarNarrow_coords,haarGeneralMul_coords,
    map_smul,boundedMulOp_productScale r hr]

theorem haarLabelMul_narrow (r:ℝ)(hr:0<r)(m:Γ→ℂ){C:ℝ}(hm:∀g,‖m g‖≤C)
    (f:HaarHilbert (actualHaar ρ)):
    haarLabelMul ρ m hm (haarNarrow ρ r hr f)=haarNarrow ρ r hr (haarLabelMul ρ m hm f):=
  haarGeneralMul_narrow ρ r hr (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) f

theorem haarGeneralMul_rescaled_limit (M:RealMat d×Γ→ℂ)(hM:Measurable M)(hMc:∀g,Continuous fun x=>M (x,g))
    {C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)(r:ℕ→ℝ)(hr:Tendsto r atTop (𝓝 0))(f:HaarHilbert (actualHaar ρ)):
    Tendsto (fun n=>haarGeneralMul ρ (rescaledSymbol (r n) M) (hM.comp (scaleProduct_measurable (r n))) (fun z=>hC _) f)
      atTop (𝓝 (haarLabelMul ρ (fun g=>M (0,g)) (fun g=>hC _) f)):=by
  have h:=actual_physical_symbol_dilation_limit M hM hMc hC0 hC r hr (actualHaarToProduct ρ f)
  exact (actualHaarToProduct ρ).symm.continuous.continuousAt.tendsto.comp h
end
end R407
