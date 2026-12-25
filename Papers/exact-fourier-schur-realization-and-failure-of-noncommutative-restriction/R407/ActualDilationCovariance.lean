import R407.ActualMatDilation
import R407.ActualAffineSchwartz
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology SchwartzMap
noncomputable section
open Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {d:ℕ}

def matScaleSchwartz (r:ℝ)(hr:0<r)(f:𝓢(R493.DVec (d*d),ℂ)):𝓢(R493.DVec (d*d),ℂ):=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ((LinearEquiv.smulOfNeZero (K:=ℝ) (M:=R493.DVec (d*d)) r hr.ne').toContinuousLinearEquiv) f
lemma matScaleSchwartz_apply (r:ℝ)(hr:0<r)(f:𝓢(R493.DVec (d*d),ℂ))(x:RealMat d):
    matScaleSchwartz r hr f (matEuclidean d x)=f (matEuclidean d (r•x)):=by
  change f (r•matEuclidean d x)=_
  rw [(matEuclidean d).map_smul]

lemma matRawScale_on_schwartz (r:ℝ)(hr:0<r)(f:𝓢(R493.DVec (d*d),ℂ)):
    matRawScale r hr (matSchwartzEmbed f)=matSchwartzEmbed (matScaleSchwartz r hr f):=by
  apply Lp.ext
  filter_upwards [matRawScale_ae r hr (matSchwartzEmbed f),
    (scaleQuasiPreserving (d:=d) hr).ae (matSchwartzEmbed_ae f),matSchwartzEmbed_ae (matScaleSchwartz r hr f)] with x h1 h2 h3
  rw [h1,h2,h3,matScaleSchwartz_apply]

lemma matDilation_covariance_schwartz (r:ℝ)(hr:0<r)(f:𝓢(R493.DVec (d*d),ℂ)):
    matFourierL2 d (matRawScale r hr (matSchwartzEmbed f))=
      ((scaleVol d r)⁻¹:ℂ)•matRawScale r⁻¹ (inv_pos.mpr hr) (matFourierL2 d (matSchwartzEmbed f)):=by
  rw [matRawScale_on_schwartz]
  let a:=matFourierL2 d (matSchwartzEmbed f)
  apply Lp.ext
  filter_upwards [matFourierL2_on_schwartz (matScaleSchwartz r hr f),
    Lp.coeFn_smul ((scaleVol d r)⁻¹:ℂ) (matRawScale r⁻¹ (inv_pos.mpr hr) a),matRawScale_ae r⁻¹ (inv_pos.mpr hr) a,
    (scaleQuasiPreserving (d:=d) (inv_pos.mpr hr)).ae (matFourierL2_on_schwartz f)] with x h1 h2 h3 h4
  change matFourierL2 d (matSchwartzEmbed (matScaleSchwartz r hr f)) x=(((scaleVol d r)⁻¹:ℂ)•matRawScale r⁻¹ (inv_pos.mpr hr) a) x
  rw [h1,h2]
  change matFourierIntegral _ x=((scaleVol d r)⁻¹:ℂ)*matRawScale r⁻¹ (inv_pos.mpr hr) a x
  rw [h3,h4]
  simp_rw [matScaleSchwartz_apply]
  exact matFourierIntegral_scale r hr (fun y:RealMat d=>f (matEuclidean d y)) x

/-- Actual unitary Fourier transform conjugates physical pullback by
positive r to frequency pullback by 1/r with the exact Lebesgue Jacobian. -/
theorem matDilation_covariance (r:ℝ)(hr:0<r)(f:MatL2 d):
    matFourierL2 d (matRawScale r hr f)=((scaleVol d r)⁻¹:ℂ)•matRawScale r⁻¹ (inv_pos.mpr hr) (matFourierL2 d f):=by
  let S:=matRawScaleL (d:=d) r hr
  let U:=matRawScaleL (d:=d) r⁻¹ (inv_pos.mpr hr)
  have h := matSchwartzEmbed_dense (d:=d)
  exact congrFun (h.equalizer ((matFourierL2 d).continuous.comp S.continuous)
    (continuous_const_smul ((scaleVol d r)⁻¹:ℂ) |>.comp (U.continuous.comp (matFourierL2 d).continuous))
    (funext (fun s=>matDilation_covariance_schwartz r hr s))) f
end
end R407
