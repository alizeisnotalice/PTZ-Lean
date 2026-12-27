import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual polar-coordinate Jacobian and differential identity for
a real-valued smooth one-form on the complex plane. The orientation
is positive (counterclockwise). No global Green theorem assumed.
Source-only. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal NNReal Classical Real
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real Complex
open ContinuousLinearMap
set_option maxHeartbeats 3000000

abbrev JWRealOneForm:=ℂ→(ℂ→L[ℝ]ℝ)

def jwFormCurl (ω:JWRealOneForm)(z:ℂ):ℝ:=
  fderiv ℝ ω z 1 I-fderiv ℝ ω z I 1

def jwPolarE (p:ℝ×ℝ):ℂ:=circleMap 0 1 p.2

def jwPolarT (p:ℝ×ℝ):ℂ:=p.1 • (jwPolarE p*I)

def jwPolarP (c:ℂ)(p:ℝ×ℝ):ℂ:=c+p.1 • jwPolarE p

def jwPolarA (ω:JWRealOneForm)(c:ℂ)(p:ℝ×ℝ):ℝ:=ω (jwPolarP c p) (jwPolarE p)

def jwPolarB (ω:JWRealOneForm)(c:ℂ)(p:ℝ×ℝ):ℝ:=ω (jwPolarP c p) (jwPolarT p)

def jwCircleFormIntegral (ω:JWRealOneForm)(c:ℂ)(r:ℝ):ℝ:=
  ∫θ in (-Real.pi)..Real.pi,ω (circleMap c r θ) (circleMap 0 r θ*I)

theorem jwPolarE_norm (p:ℝ×ℝ):‖jwPolarE p‖=1:=by simp [jwPolarE]

theorem jwPolarP_circle (c:ℂ)(r θ:ℝ):
    jwPolarP c (r,θ)=circleMap c r θ:=by
  change c+(r:ℂ)*circleMap 0 1 θ=circleMap c r θ
  simp [circleMap]

theorem jwPolarT_circle (r θ:ℝ):
    jwPolarT (r,θ)=circleMap 0 r θ*I:=by
  change (r:ℂ)*(circleMap 0 1 θ*I)=circleMap 0 r θ*I
  simp [circleMap,mul_assoc]

theorem jwCircleFormIntegral_posangle (ω:JWRealOneForm)(c:ℂ)(r:ℝ):
    jwCircleFormIntegral ω c r=
      ∫θ in (0:ℝ)..(2*Real.pi),ω (circleMap c r θ) (circleMap 0 r θ*I):=by
  have hPer:Function.Periodic (fun θ=>ω (circleMap c r θ) (circleMap 0 r θ*I)) (2*Real.pi):=by
    intro θ
    dsimp only []
    rw [periodic_circleMap c r θ,periodic_circleMap 0 r θ]
  have h:=hPer.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi+2*Real.pi=Real.pi by ring,zero_add] at h
  exact h

theorem jwCircleFormIntegral_congr {ω ν:JWRealOneForm}{c:ℂ}{r:ℝ}(hr:0≤r)
    (h:EqOn ω ν (sphere c r)):
    jwCircleFormIntegral ω c r=jwCircleFormIntegral ν c r:=by
  unfold jwCircleFormIntegral
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only []
  rw [h (circleMap_mem_sphere c hr θ)]

theorem jwFormCurl_continuous {ω:JWRealOneForm}(hω:ContDiff ℝ 1 ω):
    Continuous (jwFormCurl ω):=by
  unfold jwFormCurl
  have hD:Continuous (fderiv ℝ ω):=hω.continuous_fderiv one_ne_zero
  exact ((hD.clm_apply continuous_const).clm_apply continuous_const).sub
    ((hD.clm_apply continuous_const).clm_apply continuous_const)

/-- Algebraic determinant identity for rotation of any real bilinear
form. Crucially no holomorphy of the one-form is required. -/
theorem jw_alternating_rotated (A:ℂ→L[ℝ](ℂ→L[ℝ]ℝ))(e:ℂ)(he:‖e‖=1):
    A e (e*I)-A (e*I) e=A 1 I-A I 1:=by
  have hn:e.re^2+e.im^2=1:=by
    have h:=Complex.normSq_eq_norm_sq e
    rw [he,Complex.normSq_apply] at h
    nlinarith
  have hE:e=e.re • (1:ℂ)+e.im • I:=by
    apply Complex.ext <;> simp
  have hEI:e*I=(-e.im) • (1:ℂ)+e.re • I:=by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  conv_lhs =>
    rw [show A e (e*I)=A (e.re • (1:ℂ)+e.im • I) ((-e.im) • (1:ℂ)+e.re • I) by
      rw [←hE,←hEI],
      show A (e*I) e=A ((-e.im) • (1:ℂ)+e.re • I) (e.re • (1:ℂ)+e.im • I) by
      rw [←hE,←hEI]]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  calc
    _=(e.re^2+e.im^2)*(A 1 I-A I 1):=by ring
    _=_:=by rw [hn,one_mul]

theorem jwPolarA_contDiff {ω:JWRealOneForm}(hω:ContDiff ℝ 1 ω)(c:ℂ):
    ContDiff ℝ 1 (jwPolarA ω c):=by
  have hE:ContDiff ℝ 1 jwPolarE:=(contDiff_circleMap 0 1).comp contDiff_snd
  have hP:ContDiff ℝ 1 (jwPolarP c):=contDiff_const.add (contDiff_fst.smul hE)
  exact (hω.comp hP).clm_apply hE

theorem jwPolarB_contDiff {ω:JWRealOneForm}(hω:ContDiff ℝ 1 ω)(c:ℂ):
    ContDiff ℝ 1 (jwPolarB ω c):=by
  have hE:ContDiff ℝ 1 jwPolarE:=(contDiff_circleMap 0 1).comp contDiff_snd
  have hP:ContDiff ℝ 1 (jwPolarP c):=contDiff_const.add (contDiff_fst.smul hE)
  have hT:ContDiff ℝ 1 jwPolarT:=contDiff_fst.smul (hE.mul contDiff_const)
  exact (hω.comp hP).clm_apply hT

/-- Pullback exterior derivative in ordinary polar coordinates.
The r factor is the actual determinant of the rotation-dilation. -/
theorem jwPolar_curl_identity {ω:JWRealOneForm}(hω:ContDiff ℝ 1 ω)(c:ℂ)(p:ℝ×ℝ):
    fderiv ℝ (jwPolarB ω c) p (1,0)-
      fderiv ℝ (jwPolarA ω c) p (0,1)=p.1*jwFormCurl ω (jwPolarP c p):=by
  let e:=jwPolarE p
  let DR:ℝ×ℝ→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
  let DS:ℝ×ℝ→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ
  let DE:ℝ×ℝ→L[ℝ]ℂ:=((1:ℝ→L[ℝ]ℝ).smulRight (e*I)).comp DS
  let DF:ℝ×ℝ→L[ℝ]ℂ:=((1:ℝ→L[ℝ]ℝ).smulRight ((e*I)*I)).comp DS
  let DP:ℝ×ℝ→L[ℝ]ℂ:=p.1 • DE+DR.smulRight e
  let DT:ℝ×ℝ→L[ℝ]ℂ:=p.1 • DF+DR.smulRight (e*I)
  have hE:HasFDerivAt jwPolarE DE p:=by
    exact (hasDerivAt_circleMap 0 1 p.2).hasFDerivAt.comp p DS.hasFDerivAt
  have hF:HasFDerivAt (fun q=>jwPolarE q*I) DF p:=by
    exact ((hasDerivAt_circleMap 0 1 p.2).mul_const I).hasFDerivAt.comp p DS.hasFDerivAt
  have hP:HasFDerivAt (jwPolarP c) DP p:=
    (DR.hasFDerivAt.smul hE).const_add c
  have hT:HasFDerivAt jwPolarT DT p:=DR.hasFDerivAt.smul hF
  have hw:HasFDerivAt ω (fderiv ℝ ω (jwPolarP c p)) (jwPolarP c p):=
    (hω.differentiable one_ne_zero _).hasFDerivAt
  have hA:= (hw.comp p hP).clm_apply hE
  have hB:= (hw.comp p hP).clm_apply hT
  change HasFDerivAt (jwPolarA ω c) _ p at hA
  change HasFDerivAt (jwPolarB ω c) _ p at hB
  rw [hA.fderiv,hB.fderiv]
  have hDP1:DP (1,0)=e:=by simp [DP,DE,DR,DS]
  have hDP2:DP (0,1)=p.1 • (e*I):=by simp [DP,DE,DR,DS]
  have hDT1:DT (1,0)=e*I:=by simp [DT,DF,DR,DS]
  have hDE2:DE (0,1)=e*I:=by simp [DE,DS]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,hDP1,hDP2,hDT1,hDE2]
  change (ω (jwPolarP c p) (e*I)+fderiv ℝ ω (jwPolarP c p) e (p.1 • (e*I)))-
    (ω (jwPolarP c p) (e*I)+fderiv ℝ ω (jwPolarP c p) (p.1 • (e*I)) e)=_
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [show (ω (jwPolarP c p) (e*I)+p.1*fderiv ℝ ω (jwPolarP c p) e (e*I))-
      (ω (jwPolarP c p) (e*I)+p.1*fderiv ℝ ω (jwPolarP c p) (e*I) e)=
      p.1*(fderiv ℝ ω (jwPolarP c p) e (e*I)-fderiv ℝ ω (jwPolarP c p) (e*I) e) by ring,
    jw_alternating_rotated _ _ (jwPolarE_norm p)]
  rfl

/-- The exact polar map translation on a Euclidean disk. -/
theorem jwPolarP_eq_mathlib (c:ℂ)(p:ℝ×ℝ):
    jwPolarP c p=c+Complex.polarCoord.symm p:=by
  unfold jwPolarP jwPolarE
  rw [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I]
  simp [Algebra.smul_def]

theorem jw_integral_ball_translate (g:ℂ→ℝ)(c:ℂ)(R:ℝ):
    (∫z in ball c R,g z)=∫z in ball (0:ℂ) R,g (c+z):=by
  rw [←integral_indicator isOpen_ball.measurableSet,←integral_indicator isOpen_ball.measurableSet]
  have he:(fun z:ℂ=>(ball c R).indicator g (c+z))=
      (ball (0:ℂ) R).indicator (fun z=>g (c+z)):=by
    funext z
    have h:(c+z∈ball c R)↔z∈ball (0:ℂ) R:=by simp [mem_ball,dist_eq_norm]
    by_cases hz:z∈ball (0:ℂ) R
    · simp [hz,h.mpr hz]
    · have hz':c+z∉ball c R:=fun h'=>hz (h.mp h')
      simp [hz,hz']
  rw [←he]
  exact (integral_add_left_eq_self ((ball c R).indicator g) c (μ:=volume)).symm

/-- Actual polar change of variables restricted to a disk, including
the radial and angular endpoints (null sets). -/
theorem jw_integral_ball_polar (g:ℂ→ℝ)(c:ℂ){R:ℝ}(hR:0<R):
    (∫z in ball c R,g z)=
      ∫p in Icc (0:ℝ) R×ˢ Icc (-Real.pi) Real.pi,p.1*g (jwPolarP c p):=by
  let T:=Ioi (0:ℝ)×ˢ Ioo (-Real.pi) Real.pi
  let P:=Ioo (0:ℝ) R×ˢ Ioo (-Real.pi) Real.pi
  let H:ℂ→ℝ:=(ball 0 R).indicator (fun z=>g (c+z))
  let F(p:ℝ×ℝ):ℝ:=p.1*g (jwPolarP c p)
  have hEq:=Complex.integral_comp_polarCoord_symm H
  change (∫p in T,p.1 • H (Complex.polarCoord.symm p))=(∫z,H z) at hEq
  change (∫p in T,p.1 • H (Complex.polarCoord.symm p))=(∫z,H z) at hEq
  have hT:MeasurableSet T:=measurableSet_Ioi.prod measurableSet_Ioo
  have hP:MeasurableSet P:=measurableSet_Ioo.prod measurableSet_Ioo
  have hInd:T.indicator (fun p=>p.1 • H (Complex.polarCoord.symm p))=P.indicator F:=by
    funext p
    by_cases hp:p∈T
    · have hp0:0<p.1:=hp.1
      have hM:Complex.polarCoord.symm p∈ball (0:ℂ) R↔p∈P:=by
        change (dist (Complex.polarCoord.symm p) 0<R)↔_
        rw [dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hp0]
        exact ⟨fun h=>⟨⟨hp0,h⟩,hp.2⟩,fun h=>h.1.2⟩
      by_cases h:p∈P
      · rw [Set.indicator_of_mem hp,Set.indicator_of_mem h]
        change p.1 • (ball (0:ℂ) R).indicator (fun z=>g (c+z)) (Complex.polarCoord.symm p)=F p
        rw [Set.indicator_of_mem (hM.mpr h)]
        simp [F,jwPolarP_eq_mathlib,smul_eq_mul]
      · have hn:Complex.polarCoord.symm p∉ball (0:ℂ) R:=fun hh=>h (hM.mp hh)
        rw [Set.indicator_of_mem hp,Set.indicator_of_notMem h]
        change p.1 • (ball (0:ℂ) R).indicator (fun z=>g (c+z)) (Complex.polarCoord.symm p)=0
        rw [Set.indicator_of_notMem hn,smul_zero]
    · have hn:p∉P:=fun h=>hp ⟨h.1.1,h.2⟩
      simp [hp,hn]
  rw [←integral_indicator hT,hInd,integral_indicator hP] at hEq
  rw [jw_integral_ball_translate,←integral_indicator isOpen_ball.measurableSet]
  change (∫z,H z)=_
  rw [←hEq]
  exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)

#print axioms jwPolar_curl_identity
#print axioms jw_integral_ball_polar
#print axioms jwCircleFormIntegral_posangle
end Caloric.Actual
