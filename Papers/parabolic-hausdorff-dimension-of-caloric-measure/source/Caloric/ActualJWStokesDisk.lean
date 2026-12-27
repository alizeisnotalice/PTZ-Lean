import Caloric.ActualJWStokesPolar

/-! True full disk Green/Stokes formula for an arbitrary globally
C¹ real one-form.  Derived by applying the existing rectangular
divergence theorem to the actual polar pullback and its measured
Jacobian, with exact cancelling seam. Source-only. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal NNReal Classical Real
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex Real
set_option maxHeartbeats 3000000

theorem jwPolarA_seam (ω:JWRealOneForm)(c:ℂ)(r:ℝ):
    jwPolarA ω c (r,Real.pi)=jwPolarA ω c (r,-Real.pi):=by
  have hE:circleMap 0 1 Real.pi=circleMap 0 1 (-Real.pi):=by
    simpa only [show -Real.pi+2*Real.pi=Real.pi by ring] using periodic_circleMap 0 1 (-Real.pi)
  unfold jwPolarA jwPolarP jwPolarE
  simp only [Prod.fst,Prod.snd,hE]

theorem jwPolarB_zero (ω:JWRealOneForm)(c:ℂ)(θ:ℝ):
    jwPolarB ω c (0,θ)=0:=by simp [jwPolarB,jwPolarT]

theorem jw_disk_stokes (ω:JWRealOneForm)(hω:ContDiff ℝ 1 ω)(c:ℂ){R:ℝ}(hR:0<R):
    jwCircleFormIntegral ω c R=∫z in ball c R,jwFormCurl ω z:=by
  let A:=jwPolarA ω c
  let B:=jwPolarB ω c
  let G:ℝ×ℝ→ℝ:=-A
  let a:ℝ×ℝ:=(0,-Real.pi)
  let b:ℝ×ℝ:=(R,Real.pi)
  have hle:a≤b:=⟨hR.le,by linarith [Real.pi_pos]⟩
  have hA:ContDiff ℝ 1 A:=jwPolarA_contDiff hω c
  have hB:ContDiff ℝ 1 B:=jwPolarB_contDiff hω c
  have hG:ContDiff ℝ 1 G:=hA.neg
  have hD:∀p:ℝ×ℝ,fderiv ℝ B p (1,0)+fderiv ℝ G p (0,1)=
      p.1*jwFormCurl ω (jwPolarP c p):=by
    intro p
    unfold G
    rw [fderiv_neg,ContinuousLinearMap.neg_apply,←sub_eq_add_neg]
    exact jwPolar_curl_identity hω c p
  have hIC:Continuous (fun p:ℝ×ℝ=>fderiv ℝ B p (1,0)+fderiv ℝ G p (0,1)):=
    ((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hI:IntegrableOn (fun p:ℝ×ℝ=>fderiv ℝ B p (1,0)+fderiv ℝ G p (0,1))
      (Icc a b):=hIC.continuousOn.integrableOn_compact isCompact_Icc
  have hGreen:=integral_divergence_prod_Icc_of_hasFDerivAt_of_le B G
    (fderiv ℝ B) (fderiv ℝ G) a b hle hB.continuous.continuousOn hG.continuous.continuousOn
    (fun p _=>(hB.differentiable one_ne_zero p).hasFDerivAt)
    (fun p _=>(hG.differentiable one_ne_zero p).hasFDerivAt) hI
  have hL:(∫p in Icc a b,fderiv ℝ B p (1,0)+fderiv ℝ G p (0,1))=
      ∫z in ball c R,jwFormCurl ω z:=by
    simp_rw [hD]
    rw [jw_integral_ball_polar _ _ hR]
    rw [Icc_prod_Icc]
  have hSeam: (∫r in (0:ℝ)..R,G (r,Real.pi))=
      ∫r in (0:ℝ)..R,G (r,-Real.pi):=by
    apply intervalIntegral.integral_congr
    intro r _
    exact congrArg Neg.neg (jwPolarA_seam ω c r)
  have hZero:(∫θ in (-Real.pi)..Real.pi,B (0,θ))=0:=by
    simp only [B,jwPolarB_zero,intervalIntegral.integral_zero]
  have hOuter:(∫θ in (-Real.pi)..Real.pi,B (R,θ))=jwCircleFormIntegral ω c R:=by
    unfold B jwCircleFormIntegral
    apply intervalIntegral.integral_congr
    intro θ _
    unfold jwPolarB
    dsimp only []
    rw [jwPolarP_circle,jwPolarT_circle]
  change (∫p in Icc a b,fderiv ℝ B p (1,0)+fderiv ℝ G p (0,1))=
    (((∫r in (0:ℝ)..R,G (r,Real.pi))-(∫r in (0:ℝ)..R,G (r,-Real.pi)))+
      ∫θ in (-Real.pi)..Real.pi,B (R,θ))-
        ∫θ in (-Real.pi)..Real.pi,B (0,θ) at hGreen
  rw [hL,hSeam,sub_self,zero_add,hZero,sub_zero,hOuter] at hGreen
  exact hGreen.symm

#print axioms jw_disk_stokes
end Caloric.Actual
