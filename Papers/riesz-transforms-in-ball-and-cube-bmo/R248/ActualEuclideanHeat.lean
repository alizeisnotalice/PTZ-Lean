import R248.ActualConvolution
import R245.ActualP2Complete

/-! True normalized Euclidean heat kernel, exact identification with
the verified product Gaussian, its actual coordinate derivative, and
Gaussian Fourier identities with the precise 2π convention. -/
namespace R248.Actual
open MeasureTheory Filter Set Complex
open scoped ENNReal FourierTransform RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 3000000

def heatReal {d:ℕ} (t:ℝ) (x:Space d):ℝ:=(4*Real.pi*t)^(-(d:ℝ)/2)*Real.exp (-‖x‖^2/(4*t))
def heatComplex {d:ℕ} (t:ℝ) (x:Space d):ℂ:=heatReal t x

def gradHeatReal {d:ℕ} (t:ℝ) (j:Fin d) (x:Space d):ℝ:=(-x j/(2*t))*heatReal t x
def gradHeatComplex {d:ℕ} (t:ℝ) (j:Fin d) (x:Space d):ℂ:=gradHeatReal t j x

theorem heatReal_nonneg {d:ℕ} (t:ℝ) (ht:0 < t) (x:Space d):0 ≤ heatReal t x:=by unfold heatReal;positivity

theorem heatReal_eq_product {d:ℕ} (t:ℝ) (ht:0 < t) (x:Space d):
    heatReal t x=R245.heatKernel d t (EuclideanSpace.measurableEquiv (Fin d) x) 0:=by
  rw [R245.heatKernel_exp _ _ _ ht]
  unfold heatReal R245.radiusSq
  rw [PiLp.norm_sq_eq_of_L2 (fun _:Fin d=>ℝ) x]
  congr 2
  have hsum:(∑ i:Fin d,‖x i‖^2)=∑ i:Fin d,(0-(EuclideanSpace.measurableEquiv (Fin d) x)) i^2:=by
    apply Finset.sum_congr rfl
    intro i hi
    change ‖x i‖^2=(0-x i)^2
    simp [Real.norm_eq_abs,sq_abs]
  rw [hsum]

theorem gradHeatReal_eq_product {d:ℕ} (t:ℝ) (ht:0 < t) (j:Fin d) (x:Space d):
    gradHeatReal t j x=R245.heatDK t j (EuclideanSpace.measurableEquiv (Fin d) x) 0:=by
  rw [gradHeatReal,heatReal_eq_product t ht,R245.heatDK]
  congr 1
  change -x j/(2*t)=(0-x j)/(2*t)
  ring

theorem heatReal_integrable {d:ℕ} (t:ℝ) (ht:0 < t):Integrable (heatReal (d:=d) t):=by
  let E:=EuclideanSpace.measurableEquiv (Fin d)
  have H:=R245.heatKernel_integrable t (0:R245.HeatSpace d) ht
  have hI:=((EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).integrable_comp_emb E.measurableEmbedding).mpr H
  apply hI.congr
  exact Eventually.of_forall fun x=>by
    change R245.heatKernel d t 0 (E x)=heatReal t x
    rw [R245.heatKernel_symm,heatReal_eq_product t ht]

theorem heatReal_mass {d:ℕ} (t:ℝ) (ht:0 < t):∫ x:Space d,heatReal t x=1:=by
  let E:=EuclideanSpace.measurableEquiv (Fin d)
  have he:(heatReal (d:=d) t)=(fun x:Space d=>R245.heatKernel d t 0 (E x)):=by
    funext x
    rw [R245.heatKernel_symm,heatReal_eq_product t ht]
  rw [he,(EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).integral_comp E.measurableEmbedding,
    R245.heatKernel_mass _ _ ht]

theorem heatComplex_integrable {d:ℕ} (t:ℝ) (ht:0 < t):Integrable (heatComplex (d:=d) t):=
  (heatReal_integrable t ht).ofReal

theorem heatReal_continuous {d:ℕ} (t:ℝ):Continuous (heatReal (d:=d) t):=by unfold heatReal;fun_prop

theorem gradHeatReal_continuous {d:ℕ} (t:ℝ) (j:Fin d):Continuous (gradHeatReal t j):=by
  unfold gradHeatReal
  exact ((EuclideanSpace.proj j).continuous.neg.div_const _).mul (heatReal_continuous t)

theorem gradHeatReal_integrable {d:ℕ} (t:ℝ) (ht:0 < t) (j:Fin d):Integrable (gradHeatReal t j):=by
  let E:=EuclideanSpace.measurableEquiv (Fin d)
  have he:(gradHeatReal t j)=(fun x:Space d=>R245.heatDK t j (E x) 0):=funext (gradHeatReal_eq_product t ht j)
  rw [he]
  change Integrable ((fun y:R245.HeatSpace d=>R245.heatDK t j y 0) ∘ E)
  apply ((EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).integrable_comp_emb E.measurableEmbedding).mpr
  have hM:Measurable (fun x:R245.HeatSpace d=>R245.heatDK t j x 0):=
    (R245.heatDK_measurable j).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  apply ((R245.heatKernel_integrable (2*t) (0:R245.HeatSpace d) (by positivity)).const_mul (R245.heatDKEnvelope d t)).mono'
    hM.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,R245.heatKernel_symm (2*t) 0 x]
  exact R245.heatDK_wider_bound t ht j x 0

theorem gradHeatComplex_integrable {d:ℕ} (t:ℝ) (ht:0 < t) (j:Fin d):Integrable (gradHeatComplex t j):=
  (gradHeatReal_integrable t ht j).ofReal

theorem heatComplex_fourier {d:ℕ} (t:ℝ) (ht:0 < t) (ξ:Space d):
    𝓕 (heatComplex (d:=d) t) ξ=(Real.exp (-4*Real.pi^2*t*‖ξ‖^2):ℂ):=by
  let a:ℝ:=1/(4*t)
  let c:ℝ:=(4*Real.pi*t)^(-(d:ℝ)/2)
  have ha:0 < a:=by dsimp [a];positivity
  have hc:0 < c:=by dsimp [c];positivity
  have he:(heatComplex (d:=d) t)=(fun x:Space d=>(c:ℂ)*Complex.exp (-(a:ℂ)*(‖x‖:ℂ)^2)):=by
    funext x
    unfold heatComplex heatReal
    rw [Complex.ofReal_mul,Complex.ofReal_exp]
    change (c:ℂ)*Complex.exp ((-‖x‖^2/(4*t):ℝ):ℂ)=_
    congr 2
    push_cast
    dsimp [a]
    push_cast
    ring
  rw [he]
  have H:=congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar (volume:Measure (Space d))
    (innerₗ (Space d)) (fun x:Space d=>Complex.exp (-(a:ℂ)*(‖x‖:ℂ)^2)) (c:ℂ)) ξ
  change 𝓕 (fun x:Space d=>(c:ℂ) • Complex.exp (-(a:ℂ)*(‖x‖:ℂ)^2)) ξ=
    (c:ℂ) • 𝓕 (fun x:Space d=>Complex.exp (-(a:ℂ)*(‖x‖:ℂ)^2)) ξ at H
  simp only [smul_eq_mul] at H
  rw [H,fourierIntegral_gaussian_innerProductSpace (show 0 < (a:ℂ).re from by simpa using ha),finrank_euclideanSpace_fin]
  have hp:0 < 4*Real.pi*t:=by positivity
  have hratio:Real.pi/a=4*Real.pi*t:=by dsimp [a];field_simp;ring
  have hpow:((Real.pi:ℂ)/(a:ℂ))^((d:ℂ)/2)=(((4*Real.pi*t)^((d:ℝ)/2):ℝ):ℂ):=by
    rw [←Complex.ofReal_div,hratio,Complex.ofReal_cpow hp.le]
    congr 1
    push_cast
    ring
  rw [hpow,←mul_assoc,←Complex.ofReal_mul]
  have hcc:c*(4*Real.pi*t)^((d:ℝ)/2)=1:=by
    dsimp [c]
    rw [show -(d:ℝ)/2= -((d:ℝ)/2) by ring,Real.rpow_neg hp.le,inv_mul_cancel₀ (Real.rpow_pos_of_pos hp _).ne']
  rw [hcc,Complex.ofReal_one,one_mul,Complex.ofReal_exp]
  congr 1
  push_cast
  dsimp [a]
  field_simp
  ring

theorem heatReal_hasFDerivAt {d:ℕ} (t:ℝ) (ht:0 < t) (x:Space d):
    HasFDerivAt (heatReal (d:=d) t)
      ((-(heatReal t x)/(2*t)) • (innerSL ℝ) x) x:=by
  let C:ℝ:=(4*Real.pi*t)^(-(d:ℝ)/2)
  have H:=((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1/(4*t):ℝ))).exp.const_mul C
  convert H using 1
  · ext y;unfold heatReal C
    congr 1
    ring
  · ext y
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    unfold C heatReal
    rw [show -(1/(4*t):ℝ)*‖x‖^2= -‖x‖^2/(4*t) by ring]
    ring

theorem heatComplex_differentiable {d:ℕ} (t:ℝ) (ht:0 < t):Differentiable ℝ (heatComplex (d:=d) t):=
  fun x=>(Complex.ofRealCLM.hasFDerivAt.comp x (heatReal_hasFDerivAt t ht x)).differentiableAt

theorem heatComplex_directional_deriv {d:ℕ} (t:ℝ) (ht:0 < t) (j:Fin d) (x:Space d):
    fderiv ℝ (heatComplex (d:=d) t) x (EuclideanSpace.single j 1)=gradHeatComplex t j x:=by
  have H:=Complex.ofRealCLM.hasFDerivAt.comp x (heatReal_hasFDerivAt t ht x)
  change HasFDerivAt (heatComplex (d:=d) t) _ x at H
  rw [H.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    innerSL_apply,EuclideanSpace.inner_single_right,one_mul,Complex.ofRealCLM_apply,starRingEnd_apply,star_trivial]
  unfold gradHeatComplex gradHeatReal
  push_cast
  ring

theorem gradHeatComplex_fourier {d:ℕ} (t:ℝ) (ht:0 < t) (j:Fin d) (ξ:Space d):
    𝓕 (gradHeatComplex t j) ξ=
      (2*Real.pi*Complex.I*(ξ j:ℂ))*(Real.exp (-4*Real.pi^2*t*‖ξ‖^2):ℂ):=by
  let v:Space d:=EuclideanSpace.single j 1
  let L:=innerSL ℝ (E:=Space d)
  let p:Space d → ℂ:=fun x=>Real.fourierChar (-inner ℝ x ξ)
  have hp:∀ x,p x=Complex.exp (↑(-2*Real.pi*inner ℝ x ξ)*Complex.I):=by
    intro x
    simp only [p,Real.fourierChar_apply]
    push_cast
    congr 1
    ring
  have hpn:∀ x,‖p x‖=1:=fun x=>by rw [hp,Complex.norm_exp];simp
  have hdP:Differentiable ℝ p:=Real.differentiable_fourierChar_neg_bilinear_left L ξ
  have hder:∀ x,fderiv ℝ p x v=-(2*Real.pi*Complex.I*(ξ j:ℂ))*p x:=by
    intro x
    change fderiv ℝ (fun y:Space d=>(Real.fourierChar (-(L y) ξ):ℂ)) x v=_
    rw [Real.fderiv_fourierChar_neg_bilinear_left_apply L x v ξ]
    change -2*Real.pi*Complex.I*(inner ℝ v ξ:ℂ)*p x=_
    rw [show inner ℝ v ξ=ξ j by dsimp [v];simp [EuclideanSpace.inner_single_left]]
    ring
  have hm:Measurable p:=hdP.continuous.measurable
  have hInt:∀ {f:Space d → ℂ},Integrable f → Integrable (fun x=>p x*f x):=by
    intro f hf
    exact hf.bdd_mul hm.aestronglyMeasurable ⟨1,fun x=>(hpn x).le⟩
  have hder1:Integrable (fun x=>fderiv ℝ p x v*heatComplex t x):=by
    simp_rw [hder,mul_assoc]
    exact (hInt (heatComplex_integrable t ht)).const_mul _
  have hder2:Integrable (fun x=>p x*fderiv ℝ (heatComplex t) x v):=by
    simp_rw [show ∀ x,fderiv ℝ (heatComplex t) x v=gradHeatComplex t j x from heatComplex_directional_deriv t ht j]
    exact hInt (gradHeatComplex_integrable t ht j)
  have H:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hder1 hder2
    (hInt (heatComplex_integrable t ht)) hdP (heatComplex_differentiable t ht)
  simp_rw [hder,show ∀ x,fderiv ℝ (heatComplex t) x v=gradHeatComplex t j x from heatComplex_directional_deriv t ht j,mul_assoc,
    integral_const_mul,neg_mul,neg_neg] at H
  rw [←heatComplex_fourier t ht ξ]
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
  simp only [smul_eq_mul,←hp]
  simpa [mul_assoc] using H

end
end R248.Actual
