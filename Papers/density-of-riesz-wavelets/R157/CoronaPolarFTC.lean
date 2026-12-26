import R157.CoronaWirtingerCalculus
import R157.CoronaBoundaryCorrection
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
namespace R157
open Real
open Set Filter Function Complex MeasureTheory Metric
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

def coronaAngularMean (G:ℝ→ℝ→ℂ)(r:ℝ):ℂ:=
  (2*Real.pi)⁻¹ • ∫θ in (0:ℝ)..(2*Real.pi),G r θ
def coronaPolarF (F:ℂ→ℂ)(r θ:ℝ):ℂ:=F ((r:ℂ)*coronaUnitCircle θ)
def coronaPolarZ (F:ℂ→ℂ)(r θ:ℝ):ℂ:=
  wirtingerZ F ((r:ℂ)*coronaUnitCircle θ)*coronaUnitCircle θ
def coronaPolarBar (F:ℂ→ℂ)(r θ:ℝ):ℂ:=
  wirtingerBar F ((r:ℂ)*coronaUnitCircle θ)*conj (coronaUnitCircle θ)

lemma coronaCircleAverage_polar (F:ℂ→ℂ)(r:ℝ):
    circleAverage F 0 r=coronaAngularMean (coronaPolarF F) r:=by
  simp [circleAverage_def,coronaAngularMean,coronaPolarF,circleMap,coronaUnitCircle,mul_comm]

lemma coronaUnitCircle_periodic:Periodic coronaUnitCircle (2*Real.pi):=by
  intro θ
  unfold coronaUnitCircle
  push_cast
  rw [add_mul,Complex.exp_add,show (2:ℂ)*Real.pi*I=2*Real.pi*I from rfl,
    Complex.exp_two_pi_mul_I,mul_one]

lemma coronaPolarMap_contDiff:ContDiff ℝ ⊤ (fun p:ℝ×ℝ=>(p.1:ℂ)*coronaUnitCircle p.2):=by
  have hR:ContDiff ℝ ⊤ (fun x:ℝ=>(x:ℂ)):=Complex.ofRealCLM.contDiff
  have hU:ContDiff ℝ ⊤ coronaUnitCircle:=by
    unfold coronaUnitCircle
    exact (Complex.contDiff_exp (𝕜:=ℝ)).comp (hR.mul contDiff_const)
  exact (hR.comp contDiff_fst).mul (hU.comp contDiff_snd)

lemma coronaPolarMap_mem {R:ℝ}{r θ:ℝ}(hr:r∈Ioo (-R) R):
    (r:ℂ)*coronaUnitCircle θ∈ball (0:ℂ) R:=by
  rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,coronaUnitCircle_norm,mul_one,Real.norm_eq_abs]
  exact abs_lt.mpr hr

lemma coronaPolar_contDiff {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R)):
    ContDiffOn ℝ 1 (coronaPolarF F).uncurry (Ioo (-R) R ×ˢ (uIcc (0:ℝ) (2*Real.pi))):=by
  apply hF.comp (coronaPolarMap_contDiff.of_le (by simp)).contDiffOn
  intro p hp
  exact coronaPolarMap_mem hp.1

lemma coronaPolar_diff {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R))
    {r θ:ℝ}(hr:r∈Ioo (-R) R):
    DifferentiableAt ℝ F ((r:ℂ)*coronaUnitCircle θ):=
  (hF.differentiableOn_one _ (coronaPolarMap_mem hr)).differentiableAt
    (isOpen_ball.mem_nhds (coronaPolarMap_mem hr))

/-- Honest parametric angular derivative: the only premises are
actual C¹ on the parameter rectangle and the literal pointwise
scalar derivative. The identity follows the interval-integral theorem
in Mathlib and evaluates the resulting real linear map at one. -/
theorem coronaAngularMean_hasDerivAt {G Gd:ℝ→ℝ→ℂ}{u:Set ℝ}{r:ℝ}
    (hu:IsOpen u)(hr:r∈u)
    (hG:ContDiffOn ℝ 1 G.uncurry (u ×ˢ (uIcc (0:ℝ) (2*Real.pi))))
    (hGd:ContinuousOn Gd.uncurry (u ×ˢ (uIcc (0:ℝ) (2*Real.pi))))
    (hDer:∀x∈u,∀θ∈uIcc (0:ℝ) (2*Real.pi),HasDerivAt (fun y=>G y θ) (Gd x θ) x):
    HasDerivAt (coronaAngularMean G) (coronaAngularMean Gd r) r:=by
  have hJ:=intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ:=volume) (hu.mem_nhds hr) hG
  have hR:∀θ∈uIcc (0:ℝ) (2*Real.pi),fderiv ℝ (fun x=>G x θ) r=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (Gd r θ):=
    fun θ hθ=>(hDer r hr θ hθ).hasFDerivAt.fderiv
  have hInt:IntervalIntegrable (fun θ=>fderiv ℝ (fun x=>G x θ) r) volume 0 (2*Real.pi):=by
    have hc:ContinuousOn (fun θ=>(ContinuousLinearMap.id ℝ ℝ).smulRight (Gd r θ)) (uIcc (0:ℝ) (2*Real.pi)):=by
      have hh:ContinuousOn (Gd r) (uIcc (0:ℝ) (2*Real.pi)):=
        hGd.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ=>⟨hr,hθ⟩)
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn hh
    exact hc.intervalIntegrable.congr (fun θ hθ=>(hR θ (uIoc_subset_uIcc hθ)).symm)
  have hK:=hJ.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply hInt] at hK
  have hEq:(∫θ in (0:ℝ)..(2*Real.pi),(fderiv ℝ (fun x=>G x θ) r) 1)=
      ∫θ in (0:ℝ)..(2*Real.pi),Gd r θ:=by
    apply intervalIntegral.integral_congr
    intro θ hθ
    change (fderiv ℝ (fun x=>G x θ) r) 1=Gd r θ
    rw [hR θ hθ,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
  rw [hEq] at hK
  unfold coronaAngularMean
  convert hK.const_smul ((2*Real.pi)⁻¹:ℝ) using 1

lemma coronaPolar_derivative_angular {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R))
    {r θ:ℝ}(hr:r∈Ioo (-R) R):
    HasDerivAt (coronaPolarF F r)
      (I*(r:ℂ)*(coronaPolarZ F r θ-coronaPolarBar F r θ)) θ:=
  coronaPolar_angular_deriv (coronaPolar_diff hF hr)
lemma coronaPolar_derivative_radial {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R))
    {r θ:ℝ}(hr:r∈Ioo (-R) R):
    HasDerivAt (fun t=>coronaPolarF F t θ)
      (coronaPolarZ F r θ+coronaPolarBar F r θ) r:=
  coronaPolar_radial_deriv (coronaPolar_diff hF hr)

lemma coronaPolarZ_continuousOn {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R)):
    ContinuousOn (coronaPolarZ F).uncurry (Ioo (-R) R ×ˢ uIcc (0:ℝ) (2*Real.pi)):=by
  have h:=hF.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hd:ContinuousOn (fun p:ℝ×ℝ=>fderiv ℝ F ((p.1:ℂ)*coronaUnitCircle p.2))
      (Ioo (-R) R ×ˢ uIcc (0:ℝ) (2*Real.pi)):=
    h.comp coronaPolarMap_contDiff.continuous.continuousOn (fun p hp=>coronaPolarMap_mem hp.1)
  have h1:ContinuousOn (fun p:ℝ×ℝ=>(fderiv ℝ F ((p.1:ℂ)*coronaUnitCircle p.2)) 1) _ :=
    (ContinuousLinearMap.apply ℝ ℂ (1:ℂ)).continuous.comp_continuousOn hd
  have hI:ContinuousOn (fun p:ℝ×ℝ=>(fderiv ℝ F ((p.1:ℂ)*coronaUnitCircle p.2)) I) _ :=
    (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn hd
  have hc:Continuous coronaUnitCircle:=continuous_iff_continuousAt.mpr (fun x=>(coronaUnitCircle_hasDerivAt x).continuousAt)
  exact (((h1.sub (continuousOn_const.mul hI)).div_const 2).mul (hc.comp continuous_snd).continuousOn)
lemma coronaPolarBar_continuousOn {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R)):
    ContinuousOn (coronaPolarBar F).uncurry (Ioo (-R) R ×ˢ uIcc (0:ℝ) (2*Real.pi)):=by
  have h:=hF.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hd:ContinuousOn (fun p:ℝ×ℝ=>fderiv ℝ F ((p.1:ℂ)*coronaUnitCircle p.2))
      (Ioo (-R) R ×ˢ uIcc (0:ℝ) (2*Real.pi)):=
    h.comp coronaPolarMap_contDiff.continuous.continuousOn (fun p hp=>coronaPolarMap_mem hp.1)
  have h1:ContinuousOn (fun p:ℝ×ℝ=>(fderiv ℝ F ((p.1:ℂ)*coronaUnitCircle p.2)) 1) _ :=
    (ContinuousLinearMap.apply ℝ ℂ (1:ℂ)).continuous.comp_continuousOn hd
  have hI:ContinuousOn (fun p:ℝ×ℝ=>(fderiv ℝ F ((p.1:ℂ)*coronaUnitCircle p.2)) I) _ :=
    (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn hd
  have hc:Continuous coronaUnitCircle:=continuous_iff_continuousAt.mpr (fun x=>(coronaUnitCircle_hasDerivAt x).continuousAt)
  exact (((h1.add (continuousOn_const.mul hI)).div_const 2).mul
    (Complex.continuous_conj.comp (hc.comp continuous_snd)).continuousOn)

theorem coronaCircleAverage_radial_derivative {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R))
    {r:ℝ}(hr:r∈Ioo (-R) R):
    HasDerivAt (circleAverage F 0)
      (coronaAngularMean (fun r θ=>coronaPolarZ F r θ+coronaPolarBar F r θ) r) r:=by
  rw [show circleAverage F 0=coronaAngularMean (coronaPolarF F) from funext (coronaCircleAverage_polar F)]
  exact coronaAngularMean_hasDerivAt isOpen_Ioo hr
    (coronaPolar_contDiff hF) ((coronaPolarZ_continuousOn hF).add (coronaPolarBar_continuousOn hF))
    (fun x hx θ _=>coronaPolar_derivative_radial hF hx)

end
end R157
