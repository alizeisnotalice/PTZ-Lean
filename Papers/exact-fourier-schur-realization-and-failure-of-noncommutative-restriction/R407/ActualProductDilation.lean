import R407.ActualDilationCovariance
import R407.ActualHaarSimpleMap
import R407.ActualMultiplierLimit
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}

abbrev PhysicalProductL2 (Γ:Type*) [MeasurableSpace Γ] (d:ℕ):=ProductL2 (I:=Γ) (volume:Measure (RealMat d))
def scaleProduct (r:ℝ)(z:RealMat d×Γ):RealMat d×Γ:=(r•z.1,z.2)
lemma scaleProduct_measurable (r:ℝ):Measurable (scaleProduct (Γ:=Γ) (d:=d) r):=
  (measurable_fst.const_smul r).prodMk measurable_snd
lemma scaleProduct_map {r:ℝ}(hr:0<r):
    Measure.map (scaleProduct (Γ:=Γ) (d:=d) r) ((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ))=
    ENNReal.ofReal ((scaleVol d r)⁻¹)•((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ)):=by
  change Measure.map (Prod.map (fun x:RealMat d=>r•x) id) ((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ))=_
  rw [←Measure.map_prod_map (volume:Measure (RealMat d)) (Measure.count:Measure Γ) (continuous_const_smul r).measurable measurable_id,Measure.map_id,scaleMap_volume hr,Measure.prod_smul_left]
lemma scaleProduct_QMP {r:ℝ}(hr:0<r):QuasiMeasurePreserving (scaleProduct (Γ:=Γ) (d:=d) r)
    ((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ)) ((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ)):=by
  refine ⟨scaleProduct_measurable r,?_⟩
  rw [scaleProduct_map hr]
  exact Measure.smul_absolutelyContinuous
lemma productRawScale_energy {r:ℝ}(hr:0<r)(f:PhysicalProductL2 Γ d):
    ∫⁻z:RealMat d×Γ,‖f (scaleProduct r z)‖ₑ^2 ∂((volume:Measure (RealMat d)).prod Measure.count)=
      ENNReal.ofReal ((scaleVol d r)⁻¹)*ENNReal.ofReal (‖f‖^2):=by
  have hm:Measurable (fun z:RealMat d×Γ=>‖f z‖ₑ^2):=(Lp.stronglyMeasurable f).measurable.enorm.pow_const 2
  rw [←lintegral_map hm (scaleProduct_measurable r),scaleProduct_map hr,lintegral_smul_measure,actualLp2_energy]
  rfl

def productRawScale (r:ℝ)(hr:0<r)(f:PhysicalProductL2 Γ d):PhysicalProductL2 Γ d:=
  (memLp2_of_energy ((Lp.stronglyMeasurable f).measurable.comp (scaleProduct_measurable r))
    (by change (∫⁻z:RealMat d×Γ,‖f (scaleProduct r z)‖ₑ^2∂((volume:Measure (RealMat d)).prod Measure.count))<∞;rw [productRawScale_energy hr f];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).toLp (fun z=>f (scaleProduct r z))
lemma productRawScale_ae (r:ℝ)(hr:0<r)(f:PhysicalProductL2 Γ d):
    (productRawScale r hr f:RealMat d×Γ→ℂ)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count] fun z=>f (scaleProduct r z):=MemLp.coeFn_toLp _
lemma productRawScale_norm (r:ℝ)(hr:0<r)(f:PhysicalProductL2 Γ d):
    ‖productRawScale r hr f‖=Real.sqrt ((scaleVol d r)⁻¹)*‖f‖:=by
  have he:=actualLp2_energy (productRawScale r hr f)
  have hE:(fun x:RealMat d×Γ=>‖productRawScale r hr f x‖ₑ^2)=ᵐ[((volume:Measure (RealMat d)).prod Measure.count)]fun x=>‖f (scaleProduct r x)‖ₑ^2:=(productRawScale_ae r hr f).fun_comp (fun z:ℂ=>‖z‖ₑ^2)
  rw [lintegral_congr_ae hE,productRawScale_energy hr f] at he
  have hh:=congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  have hroot:=congrArg Real.sqrt hh
  rw [Real.sqrt_mul (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_sq_eq_abs,abs_norm] at hroot
  exact hroot
lemma productRawScale_add (r:ℝ)(hr:0<r)(f g:PhysicalProductL2 Γ d):productRawScale r hr (f+g)=productRawScale r hr f+productRawScale r hr g:=by
  apply Lp.ext
  filter_upwards [productRawScale_ae r hr (f+g),productRawScale_ae r hr f,productRawScale_ae r hr g,
    Lp.coeFn_add (productRawScale r hr f) (productRawScale r hr g),
    (scaleProduct_QMP (Γ:=Γ) (d:=d) hr).ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
  rw [h1,h4]
  change (f+g) (scaleProduct r x)=productRawScale r hr f x+productRawScale r hr g x
  rw [h2,h3,h5]
  rfl
lemma productRawScale_smul (r:ℝ)(hr:0<r)(c:ℂ)(f:PhysicalProductL2 Γ d):productRawScale r hr (c•f)=c•productRawScale r hr f:=by
  apply Lp.ext
  filter_upwards [productRawScale_ae r hr (c•f),productRawScale_ae r hr f,Lp.coeFn_smul c (productRawScale r hr f),
    (scaleProduct_QMP (Γ:=Γ) (d:=d) hr).ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
  rw [h1,h3]
  change (c•f) (scaleProduct r x)=c•productRawScale r hr f x
  rw [h2,h4]
  rfl

def productRawScaleLinear (r:ℝ)(hr:0<r):PhysicalProductL2 Γ d→ₗ[ℂ]PhysicalProductL2 Γ d where
  toFun:=productRawScale r hr
  map_add':=productRawScale_add r hr
  map_smul':=productRawScale_smul r hr

def productRawScaleL (r:ℝ)(hr:0<r):PhysicalProductL2 Γ d→L[ℂ]PhysicalProductL2 Γ d:=
  (productRawScaleLinear r hr).mkContinuous (Real.sqrt ((scaleVol d r)⁻¹)) (fun f=>(productRawScale_norm r hr f).le)

lemma fiberLp_productScale (r:ℝ)(hr:0<r)(f:PhysicalProductL2 Γ d)(g:Γ):
    fiberLp volume (productRawScale r hr f) g=matRawScale r hr (fiberLp volume f g):=by
  have h:=(counted_ae_eq (volume:Measure (RealMat d)) (Lp.stronglyMeasurable (productRawScale r hr f)).measurable
    ((Lp.stronglyMeasurable f).measurable.comp (scaleProduct_measurable r))).mp (productRawScale_ae r hr f) g
  apply Lp.ext
  filter_upwards [fiberLp_ae volume (productRawScale r hr f) g,matRawScale_ae r hr (fiberLp volume f g),
    (scaleQuasiPreserving (d:=d) hr).ae (fiberLp_ae volume f g),h] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  rfl
lemma partialCoefficients_productScale (r:ℝ)(hr:0<r)(f:PhysicalProductL2 Γ d)(g:Γ):
    partialCoefficients d (productRawScale r hr f) g=((scaleVol d r)⁻¹:ℂ)•matRawScale r⁻¹ (inv_pos.mpr hr) (partialCoefficients d f g):=by
  unfold partialCoefficients
  rw [fiberLp_productScale,matDilation_covariance]

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
/-- Actual physical narrowing by positive r. It sends a spatial Fourier
field to its dilation at rξ, without an extra amplitude. -/
def haarNarrow (r:ℝ)(hr:0<r):HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ):=
  (actualHaarToProduct ρ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((((scaleVol d r)⁻¹:ℂ)•productRawScaleL r⁻¹ (inv_pos.mpr hr)).comp (actualHaarToProduct ρ).toContinuousLinearEquiv.toContinuousLinearMap)
lemma haarNarrow_coords (r:ℝ)(hr:0<r)(f:HaarHilbert (actualHaar ρ)):
    actualHaarToProduct ρ (haarNarrow ρ r hr f)=((scaleVol d r)⁻¹:ℂ)•productRawScale r⁻¹ (inv_pos.mpr hr) (actualHaarToProduct ρ f):=
  (actualHaarToProduct ρ).apply_symm_apply _
lemma haarNarrow_norm (r:ℝ)(hr:0<r)(f:HaarHilbert (actualHaar ρ)):
    ‖haarNarrow ρ r hr f‖=(Real.sqrt (scaleVol d r))⁻¹*‖f‖:=by
  rw [←(actualHaarToProduct ρ).norm_map,haarNarrow_coords,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (scaleVol_pos (d:=d) hr).le,productRawScale_norm,scaleVol_inv,inv_inv,
    LinearIsometryEquiv.norm_map,←mul_assoc]
  congr 1
  have hs:0<Real.sqrt (scaleVol d r):=Real.sqrt_pos.mpr (scaleVol_pos hr)
  have he:Real.sqrt (scaleVol d r)^2=scaleVol d r:=Real.sq_sqrt (scaleVol_pos hr).le
  rw [←he,pow_two]
  field_simp
lemma haarNarrow_coeff (r:ℝ)(hr:0<r)(f:HaarHilbert (actualHaar ρ))(g:Γ):
    partialCoefficients d (actualHaarToProduct ρ (haarNarrow ρ r hr f)) g=matRawScale r hr (partialCoefficients d (actualHaarToProduct ρ f) g):=by
  rw [haarNarrow_coords,partialCoefficients_smul_actual,partialCoefficients_productScale,scaleVol_inv,smul_smul]
  have h:((scaleVol d r)⁻¹:ℂ)*(((scaleVol d r)⁻¹:ℝ):ℂ)⁻¹=1:=by
    rw [Complex.ofReal_inv,inv_inv,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (scaleVol_pos hr).ne')]
  rw [h,one_smul]
  simp only [inv_inv]
end
end R407
