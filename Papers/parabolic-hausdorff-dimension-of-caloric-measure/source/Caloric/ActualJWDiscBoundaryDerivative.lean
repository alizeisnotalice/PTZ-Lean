import Caloric.ActualJWDiscReflection
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Turn the true annular log comparison into quantitative outward
normal derivative at the circular boundary. The derivative is the
ordinary derivative of the actual smooth reflection; the comparison
is used only on the exterior right-hand approach. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxHeartbeats 1000000

theorem jw_sandwich_radial_derivative (f:ℝ→ℝ){r R a b:ℝ}
    (hr:0<r)(hR:r<R)(h0:f r=0)(hF:DifferentiableAt ℝ f r)
    (hBd:∀t∈Ioo r R,a*(Real.log t-Real.log r)≤f t ∧
      f t≤b*(Real.log t-Real.log r)):
    a/r≤deriv f r ∧ deriv f r≤b/r:=by
  let L:=fun t:ℝ=>a*(Real.log t-Real.log r)
  let U:=fun t:ℝ=>b*(Real.log t-Real.log r)
  have hD:HasDerivAt f (deriv f r) r:=hF.hasDerivAt
  have hDL:HasDerivAt L (a/r) r:=by
    have h:=((Real.hasDerivAt_log hr.ne').sub_const (Real.log r)).const_mul a
    simpa [L,div_eq_mul_inv] using h
  have hDU:HasDerivAt U (b/r) r:=by
    have h:=((Real.hasDerivAt_log hr.ne').sub_const (Real.log r)).const_mul b
    simpa [U,div_eq_mul_inv] using h
  have hFilter:𝓝[>] r≤𝓝[≠] r:=nhdsWithin_mono _ (fun t ht=>ht.ne')
  have hE:∀ᶠt in 𝓝[>] r,t∈Ioo r R:=
    (show ∀ᶠt in 𝓝[>] r,t∈Ioi r from self_mem_nhdsWithin).and
      ((show ∀ᶠt in 𝓝 r,t∈Iio R from Iio_mem_nhds hR).filter_mono nhdsWithin_le_nhds)
  have hLE:∀ᶠt in 𝓝[>] r,slope L r t≤slope f r t:=by
    filter_upwards [hE] with t ht
    rw [slope_def_field,slope_def_field,h0]
    have hL:L r=0:=by simp [L]
    rw [hL,sub_zero,sub_zero]
    exact div_le_div_of_nonneg_right (hBd t ht).1 (sub_nonneg.mpr ht.1.le)
  have hUE:∀ᶠt in 𝓝[>] r,slope f r t≤slope U r t:=by
    filter_upwards [hE] with t ht
    rw [slope_def_field,slope_def_field,h0]
    have hU:U r=0:=by simp [U]
    rw [hU,sub_zero,sub_zero]
    exact div_le_div_of_nonneg_right (hBd t ht).2 (sub_nonneg.mpr ht.1.le)
  exact ⟨le_of_tendsto_of_tendsto (hDL.tendsto_slope.mono_left hFilter)
      (hD.tendsto_slope.mono_left hFilter) hLE,
    le_of_tendsto_of_tendsto (hD.tendsto_slope.mono_left hFilter)
      (hDU.tendsto_slope.mono_left hFilter) hUE⟩

theorem jwDiscReflectedGreen_boundary_zero (μ:Measure ℂ)(A J:Set ℂ)(c:ℂ){r:ℝ}
    (hr:0<r){z:ℂ}(hz:‖z-c‖=r):
    jwDiscReflectedGreen μ A J c r z=0:=by
  unfold jwDiscReflectedGreen
  rw [hz,jwDiscPhysicalReflection_boundary c hr hz]
  ring

theorem jwDiscPhysicalReflection_contDiffAt (c:ℂ)(r:ℝ){z:ℂ}(hz:z≠c):
    ContDiffAt ℝ 2 (jwDiscPhysicalReflection c r) z:=by
  have hDen:ContDiff ℝ 2 (fun z:ℂ=>conj (z-c)):=
    Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const)
  have hNe:conj (z-c)≠0:=by
    intro he
    have h:=congrArg conj he
    exact (sub_ne_zero.mpr hz) (by simpa only [conj_conj,map_zero] using h)
  have hInv:ContDiffAt ℝ 2 (Inv.inv:ℂ→ℂ) (conj (z-c)):=contDiffAt_inv ℝ hNe
  have hC:ContDiffAt ℝ 2 (fun w:ℂ=>(conj (w-c))⁻¹) z:=hInv.comp z hDen.contDiffAt
  have hM:ContDiffAt ℝ 2 (fun w:ℂ=>(r:ℂ)^2*(conj (w-c))⁻¹) z:=
    (contDiffAt_const (c:=(r:ℂ)^2)).mul hC
  have hA:ContDiffAt ℝ 2 (fun w:ℂ=>c+(r:ℂ)^2*(conj (w-c))⁻¹) z:=
    (contDiffAt_const (c:=c)).add hM
  change ContDiffAt ℝ 2 (fun w:ℂ=>c+(r:ℂ)^2/conj (w-c)) z
  simp only [div_eq_mul_inv]
  exact hA

theorem jwDiscReflectedGreen_contDiffAt (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hJ:IsCompact J)(c:ℂ)(r:ℝ){z:ℂ}
    (hz:z≠c)(hOff:z∉J)(hRefOff:jwDiscPhysicalReflection c r z∉J):
    ContDiffAt ℝ 2 (jwDiscReflectedGreen μ A J c r) z:=by
  have hLog:ContDiffAt ℝ 2 (fun z:ℂ=>Real.log ‖z-c‖) z:=
    ((show AnalyticAt ℂ (fun z:ℂ=>z-c) z by fun_prop).harmonicAt_log_norm
      (sub_ne_zero.mpr hz)).1
  have hV:= (jwExteriorPotential_harmonicAt μ hJ hOff).1
  have hRef:= (jwExteriorPotential_harmonicAt μ hJ hRefOff).1
  have hRC:=jwDiscPhysicalReflection_contDiffAt c r hz
  have hC:ContDiffAt ℝ 2 (jwExteriorPotential μ J∘jwDiscPhysicalReflection c r) z:=hRef.comp z hRC
  exact (((hLog.sub contDiffAt_const).const_smul (μ A).toReal).add hV).sub hC

theorem jwDiscReflectedGreen_contDiffOn_collar (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hJ:IsCompact J)(c:ℂ){r D:ℝ}(hr:0<r)(hD:2*r<D)
    (hFar:∀a∈J,D≤‖a-c‖):
    ContDiffOn ℝ 2 (jwDiscReflectedGreen μ A J c r) (jwAnnulus c (r/2) (2*r)):=by
  intro z hz
  have hR:=(jwAnnulus_mem c z (r/2) (2*r)).mp hz
  have hN:0<‖z-c‖:=(half_pos hr).trans hR.1
  have hNe:z≠c:=by intro h;rw [h,sub_self,norm_zero] at hN;exact lt_irrefl _ hN
  have hOff:z∉J:=fun h=>by linarith only [hFar z h,hR.2,hD]
  have hRefRad:‖jwDiscPhysicalReflection c r z-c‖<2*r:=by
    rw [jwDiscPhysicalReflection_norm]
    apply (div_lt_iff₀ hN).2
    nlinarith only [mul_pos hr (sub_pos.mpr hR.1),hr]
  have hRefOff:jwDiscPhysicalReflection c r z∉J:=fun h=>by linarith only [hFar _ h,hRefRad,hD]
  exact (jwDiscReflectedGreen_contDiffAt μ hJ c r hNe hOff hRefOff (A:=A)).contDiffWithinAt

/-- A real linear differential on the plane that kills the angular
unit tangent has norm equal to its absolute radial derivative. -/
theorem jw_radial_CLM_norm (L:ℂ→L[ℝ]ℝ)(e:ℂ)(he:‖e‖=1)
    (hTang:L (e*I)=0)(hRad:0≤L e):‖L‖=L e:=by
  have heNe:e≠0:=norm_ne_zero_iff.mp (by rw [he];norm_num)
  have hL:=L.le_opNorm e
  rw [he,mul_one,Real.norm_of_nonneg hRad] at hL
  apply le_antisymm _ hL
  apply ContinuousLinearMap.opNorm_le_bound _ hRad
  intro v
  let q:=v/e
  have hSplit:v=q.re • e+q.im • (e*I):=by
    have hQ:q=(q.re:ℂ)+(q.im:ℂ)*I:=by apply Complex.ext <;> simp
    calc
      v=q*e:=(div_mul_cancel₀ _ heNe).symm
      _=((q.re:ℂ)+(q.im:ℂ)*I)*e:=congrArg (fun w:ℂ=>w*e) hQ
      _=q.re • e+q.im • (e*I):=by rw [Complex.real_smul,Complex.real_smul];ring
  have hEq:L v=q.re*L e:=by
    rw [hSplit,map_add,map_smul,map_smul,hTang,smul_zero,add_zero,smul_eq_mul]
  have hN:|q.re|≤‖v‖:=by
    have h:=Complex.abs_re_le_norm q
    have he':‖q‖=‖v‖:=by unfold q;rw [norm_div,he,div_one]
    rwa [he'] at h
  rw [hEq,Real.norm_eq_abs,abs_mul,abs_of_nonneg hRad]
  exact (mul_le_mul_of_nonneg_right hN hRad).trans_eq (mul_comm _ _)

theorem jwDiscReflectedGreen_tangent_zero (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hJ:IsCompact J)(c:ℂ){r D:ℝ}(hr:0<r)(hD:2*r<D)
    (hFar:∀a∈J,D≤‖a-c‖)(e:jwUnitDirections):
    fderiv ℝ (jwDiscReflectedGreen μ A J c r) (c+r • e.val) (e.val*I)=0:=by
  let G:=jwDiscReflectedGreen μ A J c r
  let P:ℝ→ℂ:=fun θ=>c+(r:ℂ)*e.val*circleMap 0 1 θ
  have hPN:∀θ,‖P θ-c‖=r:=by
    intro θ
    unfold P
    rw [add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
      e.property,mul_one,norm_circleMap_zero,abs_one,mul_one]
  have h0:∀θ,G (P θ)=0:=fun θ=>jwDiscReflectedGreen_boundary_zero μ A J c hr (hPN θ)
  have hP0:P 0=c+r • e.val:=by simp [P,circleMap_zero,Complex.real_smul]
  have hP:HasDerivAt P (r • (e.val*I)) 0:=by
    have h:=((hasDerivAt_circleMap 0 1 0).const_mul ((r:ℂ)*e.val)).const_add c
    simpa [P,circleMap_zero,Complex.real_smul,mul_assoc] using h
  have hC:=jwDiscReflectedGreen_contDiffOn_collar μ hJ c hr hD hFar (A:=A)
  have hMem:P 0∈jwAnnulus c (r/2) (2*r):=(jwAnnulus_mem c _ _ _).mpr
    (by rw [hPN];constructor <;> linarith)
  have hG:DifferentiableAt ℝ G (P 0):=
    (hC.contDiffAt ((jwAnnulus_open c (r/2) (2*r)).mem_nhds hMem)).differentiableAt (by norm_num)
  have hD₁:HasDerivAt (G∘P) (fderiv ℝ G (P 0) (r • (e.val*I))) 0:=
    hG.hasFDerivAt.comp_hasDerivAt 0 hP
  have hD₂:HasDerivAt (G∘P) 0 0:=by
    rw [show G∘P=(fun _=> (0:ℝ)) from funext h0]
    exact hasDerivAt_const 0 0
  have hEq:=hD₁.unique hD₂
  rw [map_smul,smul_eq_mul,hP0] at hEq
  exact (mul_eq_zero.mp hEq).resolve_left hr.ne'

end Caloric.Actual
