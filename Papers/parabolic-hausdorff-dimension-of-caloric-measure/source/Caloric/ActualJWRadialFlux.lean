import Caloric.ActualJWRadialCauchyKernel
import Caloric.ActualJWSmoothNonboundaryLevel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual radial contour Cauchy flux of an arbitrary compactly
supported finite measure. Genuine Bochner Fubini over the compact
parameter interval × physical support, then the exact pole count
for every single pole. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

def jwRadialFlux (C:ℂ→ℂ)(P:ℝ→ℂ):ℝ:=
  ∫ θ in (0:ℝ)..2*π,(C (P θ)*deriv P θ).im

theorem jwCauchy_radial_flux_Fubini (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(c:ℂ)(ρ:ℝ→ℝ)(hρ:ContDiff ℝ 2 ρ)
    (hSep:∀θ,∀a∈K,jwRadialGraph c ρ θ≠a):
    jwRadialFlux (jwCauchy μ K) (jwRadialGraph c ρ)=
      ∫ a in K,(∫ θ in (0:ℝ)..2*π,
         (deriv (jwRadialGraph c ρ) θ/(jwRadialGraph c ρ θ-a)).im)∂μ:=by
  let P:=jwRadialGraph c ρ
  let F:ℝ→ℂ→ℝ:=fun θ a=>(deriv P θ/(P θ-a)).im
  have hPC:=jwRadialGraph_contDiff (c:=c) hρ
  have hProductCont:ContinuousOn (Function.uncurry F) (Icc (0:ℝ) (2*π)×ˢ K):=
    Complex.continuous_im.continuousOn.comp
      (((hPC.continuous_deriv (by norm_num)).comp continuous_fst).continuousOn.div
        (((hPC.continuous.comp continuous_fst).sub continuous_snd).continuousOn)
        (fun p hp=>sub_ne_zero.mpr (hSep p.1 p.2 hp.2)))
      (fun _ _=>mem_univ _)
  have hProdI:Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0:ℝ) (2*π))).prod (μ.restrict K)):=by
    have hI:=hProductCont.integrableOn_compact (μ:=volume.prod μ) (isCompact_Icc.prod hK)
    have hI':IntegrableOn (Function.uncurry F) (Ioc (0:ℝ) (2*π)×ˢ K) (volume.prod μ):=
      hI.mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)
    rwa [IntegrableOn,←Measure.prod_restrict] at hI'
  have hSwap:=intervalIntegral_integral_swap (a:=0) (b:=2*π) (f:=F)
      (μ:=μ.restrict K) (by rwa [uIoc_of_le Real.two_pi_pos.le])
  have hPoint (θ:ℝ):(jwCauchy μ K (P θ)*deriv P θ).im=∫a in K,F θ a∂μ:=by
    have hz:P θ∉K:=fun hh=>hSep θ (P θ) hh rfl
    obtain ⟨δ,hδ,hD⟩:=jwExterior_compact_separation hK hz
    have hI:=jwCauchyKernel_integrableOn μ hK hδ hD
    calc
      _=(∫ a in K,jwCauchyKernel (P θ) a*deriv P θ∂μ).im:=by
        rw [integral_mul_const];rfl
      _=∫ a in K,(jwCauchyKernel (P θ) a*deriv P θ).im∂μ:=
        (integral_im (hI.mul_const (deriv P θ))).symm
      _=_:=by
        apply integral_congr_ae
        exact ae_of_all _ (fun a=>by simp [F,jwCauchyKernel,div_eq_mul_inv,mul_comm])
  unfold jwRadialFlux
  change (∫ θ in (0:ℝ)..2*π, (jwCauchy μ K (P θ)*deriv P θ).im)=_
  simp_rw [hPoint]
  exact hSwap

theorem jw_actual_radial_flux_inside (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(c:ℂ)(ρ:ℝ→ℝ)(hρ:ContDiff ℝ 2 ρ)
    (hPer:Function.Periodic ρ (2*π))(hInside:∀θ,∀a∈K,‖a-c‖<ρ θ):
    jwRadialFlux (jwCauchy μ K) (jwRadialGraph c ρ)=2*π*(μ K).toReal:=by
  by_cases hn:K.Nonempty
  · obtain ⟨a₀,ha₀⟩:=hn
    have hPos (θ:ℝ):0≤ρ θ:=(norm_nonneg _).trans (hInside θ a₀ ha₀).le
    rw [jwCauchy_radial_flux_Fubini μ hK c ρ hρ
      (fun θ a ha=>jw_radial_graph_get_ne hPos (fun t=>(hInside t a ha).ne') θ)]
    calc
      _=∫ _ in K,(2*π:ℝ)∂μ:=by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
        exact jw_actual_radial_kernel_inner c a ρ hρ hPer (fun θ=>hInside θ a ha)
      _=_:=by rw [setIntegral_const,smul_eq_mul,Measure.real,mul_comm]
  · have he:K=∅:=not_nonempty_iff_eq_empty.mp hn
    simp [he,jwRadialFlux,jwCauchy]

theorem jw_actual_radial_flux_outside (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(c:ℂ)(ρ:ℝ→ℝ)(hρ:ContDiff ℝ 2 ρ)
    (hPer:Function.Periodic ρ (2*π))(hPos:∀θ,0≤ρ θ)
    (hOutside:∀θ,∀a∈K,ρ θ<‖a-c‖):
    jwRadialFlux (jwCauchy μ K) (jwRadialGraph c ρ)=0:=by
  rw [jwCauchy_radial_flux_Fubini μ hK c ρ hρ
    (fun θ a ha=>jw_radial_graph_get_ne hPos (fun t=>(hOutside t a ha).ne) θ)]
  calc
    _=∫ _ in K,(0:ℝ)∂μ:=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
      exact jw_actual_radial_kernel_outer c a ρ hρ hPer hPos (fun θ=>hOutside θ a ha)
    _=0:=by simp

theorem jw_actual_radial_twoPiece_flux (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K J:Set ℂ}(hK:IsCompact K)(hJ:IsCompact J)(c:ℂ)(ρ:ℝ→ℝ)
    (hρ:ContDiff ℝ 2 ρ)(hPer:Function.Periodic ρ (2*π))(hPos:∀θ,0≤ρ θ)
    (hInside:∀θ,∀a∈K,‖a-c‖<ρ θ)(hOutside:∀θ,∀a∈J,ρ θ<‖a-c‖):
    jwRadialFlux (fun z=>jwCauchy μ K z+jwCauchy μ J z) (jwRadialGraph c ρ)=
      2*π*(μ K).toReal:=by
  let P:=jwRadialGraph c ρ
  have hPC:=jwRadialGraph_contDiff (c:=c) hρ
  have hC (S:Set ℂ)(hS:IsCompact S)(hSep:∀θ,∀a∈S,P θ≠a):
      Continuous (fun θ=>(jwCauchy μ S (P θ)*deriv P θ).im):=by
    apply Complex.continuous_im.comp
    have hCC:Continuous (fun θ=>jwCauchy μ S (P θ)):=by
      rw [continuous_iff_continuousAt]
      intro θ
      have hz:P θ∉S:=fun hz=>hSep θ (P θ) hz rfl
      obtain ⟨δ,hδ,hZ⟩:=jwExterior_compact_separation hS hz
      exact (jwCauchy_hasDerivAt μ hS hδ hZ).continuousAt.comp hPC.continuous.continuousAt
    exact hCC.mul (hPC.continuous_deriv (by norm_num))
  have hCK:=hC K hK (fun θ a ha=>jw_radial_graph_get_ne hPos (fun t=>(hInside t a ha).ne') θ)
  have hCJ:=hC J hJ (fun θ a ha=>jw_radial_graph_get_ne hPos (fun t=>(hOutside t a ha).ne) θ)
  have hAdd:jwRadialFlux (fun z=>jwCauchy μ K z+jwCauchy μ J z) P=
      jwRadialFlux (jwCauchy μ K) P+jwRadialFlux (jwCauchy μ J) P:=by
    unfold jwRadialFlux
    simp_rw [add_mul,Complex.add_im]
    exact intervalIntegral.integral_add (hCK.intervalIntegrable _ _) (hCJ.intervalIntegrable _ _)
  rw [hAdd,jw_actual_radial_flux_inside μ hK c ρ hρ hPer hInside,
    jw_actual_radial_flux_outside μ hJ c ρ hρ hPer hPos hOutside,add_zero]

end Caloric.Actual
