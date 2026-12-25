import R407.ActualCoefficientRecovery
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology SchwartzMap
noncomputable section
open Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
variable {d:ℕ}

def scaleVol (d:ℕ)(r:ℝ):ℝ:=r^(Module.finrank ℝ (RealMat d))
lemma scaleVol_pos {r:ℝ}(hr:0<r):0<scaleVol d r:=pow_pos hr _
lemma scaleVol_inv (r:ℝ):scaleVol d r⁻¹=(scaleVol d r)⁻¹:=inv_pow _ _
lemma scaleMap_volume {r:ℝ}(hr:0<r):Measure.map (fun x:RealMat d=>r•x) volume=
    ENNReal.ofReal ((scaleVol d r)⁻¹)•(volume:Measure (RealMat d)):=by
  rw [map_addHaar_smul volume hr.ne']
  congr 2
  exact abs_of_pos (inv_pos.mpr (scaleVol_pos (d:=d) hr))
lemma scaleQuasiPreserving {r:ℝ}(hr:0<r):QuasiMeasurePreserving (fun x:RealMat d=>r•x) volume volume:=by
  refine ⟨continuous_const_smul r|>.measurable,?_⟩
  rw [scaleMap_volume hr]
  exact Measure.smul_absolutelyContinuous

lemma matRawScale_energy {r:ℝ}(hr:0<r)(f:MatL2 d):
    ∫⁻x:RealMat d,‖f (r•x)‖ₑ^2 ∂volume=
      ENNReal.ofReal ((scaleVol d r)⁻¹)*ENNReal.ofReal (‖f‖^2):=by
  have hm:Measurable (fun x:RealMat d=>‖f x‖ₑ^2):=(Lp.stronglyMeasurable f).measurable.enorm.pow_const 2
  rw [←lintegral_map hm (continuous_const_smul r).measurable,scaleMap_volume hr,lintegral_smul_measure,actualLp2_energy]
  rfl

/-- Actual scalar physical/frequency pullback on the full Lebesgue L²
space, with the exact Euclidean Jacobian in its norm. -/
def matRawScale (r:ℝ)(hr:0<r)(f:MatL2 d):MatL2 d:=
  (memLp2_of_energy ((Lp.stronglyMeasurable f).measurable.comp (continuous_const_smul r).measurable)
    (by change (∫⁻x:RealMat d,‖f (r•x)‖ₑ^2∂volume)<∞;rw [matRawScale_energy hr f];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).toLp (fun x=>f (r•x))
lemma matRawScale_ae (r:ℝ)(hr:0<r)(f:MatL2 d):(matRawScale r hr f:RealMat d→ℂ)=ᵐ[volume] fun x=>f (r•x):=
  MemLp.coeFn_toLp _
lemma matRawScale_norm (r:ℝ)(hr:0<r)(f:MatL2 d):
    ‖matRawScale r hr f‖=Real.sqrt ((scaleVol d r)⁻¹)*‖f‖:=by
  have he:=actualLp2_energy (matRawScale r hr f)
  have hE:(fun x:RealMat d=>‖matRawScale r hr f x‖ₑ^2)=ᵐ[volume]fun x=>‖f (r•x)‖ₑ^2:=(matRawScale_ae r hr f).fun_comp (fun z:ℂ=>‖z‖ₑ^2)
  rw [lintegral_congr_ae hE,matRawScale_energy hr f] at he
  have hh:=congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  have hroot:=congrArg Real.sqrt hh
  rw [Real.sqrt_mul (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_sq_eq_abs,abs_norm] at hroot
  exact hroot

lemma matRawScale_add (r:ℝ)(hr:0<r)(f g:MatL2 d):matRawScale r hr (f+g)=matRawScale r hr f+matRawScale r hr g:=by
  apply Lp.ext
  filter_upwards [matRawScale_ae r hr (f+g),matRawScale_ae r hr f,matRawScale_ae r hr g,
    Lp.coeFn_add (matRawScale r hr f) (matRawScale r hr g),
    (scaleQuasiPreserving (d:=d) hr).ae (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
  rw [h1,h4]
  change (f+g) (r•x)=matRawScale r hr f x+matRawScale r hr g x
  rw [h2,h3,h5]
  rfl
lemma matRawScale_smul (r:ℝ)(hr:0<r)(c:ℂ)(f:MatL2 d):matRawScale r hr (c•f)=c•matRawScale r hr f:=by
  apply Lp.ext
  filter_upwards [matRawScale_ae r hr (c•f),matRawScale_ae r hr f,Lp.coeFn_smul c (matRawScale r hr f),
    (scaleQuasiPreserving (d:=d) hr).ae (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
  rw [h1,h3]
  change (c•f) (r•x)=c•matRawScale r hr f x
  rw [h2,h4]
  rfl

def matRawScaleLinear (r:ℝ)(hr:0<r):MatL2 d→ₗ[ℂ]MatL2 d where
  toFun:=matRawScale r hr
  map_add':=matRawScale_add r hr
  map_smul':=matRawScale_smul r hr
def matRawScaleL (r:ℝ)(hr:0<r):MatL2 d→L[ℂ]MatL2 d:=
  (matRawScaleLinear r hr).mkContinuous (Real.sqrt ((scaleVol d r)⁻¹)) (fun f=>(matRawScale_norm r hr f).le)

lemma matPairing_scale_cancel (r:ℝ)(hr:0<r)(x ξ:RealMat d):
    matPairing (r•x) (r⁻¹•ξ)=matPairing x ξ:=by
  unfold matPairing
  rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

lemma matFourierIntegral_scale (r:ℝ)(hr:0<r)(f:RealMat d→ℂ)(ξ:RealMat d):
    matFourierIntegral (fun x=>f (r•x)) ξ=((scaleVol d r)⁻¹:ℂ)*matFourierIntegral f (r⁻¹•ξ):=by
  unfold matFourierIntegral
  let g:=fun x:RealMat d=>Complex.exp ((-2*Real.pi*matPairing x (r⁻¹•ξ):ℝ)*Complex.I)*f x
  have he:(fun x:RealMat d=>Complex.exp ((-2*Real.pi*matPairing x ξ:ℝ)*Complex.I)*f (r•x))=fun x=>g (r•x):=by
    funext x
    unfold g
    rw [matPairing_scale_cancel r hr x ξ]
  rw [he,integral_comp_smul_of_nonneg volume g r (hR:=hr.le),RCLike.real_smul_eq_coe_mul]
  change (((scaleVol d r)⁻¹:ℝ):ℂ)*(∫ x,g x)=((scaleVol d r:ℝ):ℂ)⁻¹*(∫ x,g x)
  rw [Complex.ofReal_inv]
end
end R407
