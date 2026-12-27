import Caloric.ActualJWCriticalOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Local analytic residue of the actual Green closed form at one
isolated interior critical zero.  We retain its multiplicity m and
the value G(ξ); neither the zero count nor G(ξ) is set by convention.
The punctured-filter argument yields uniform angular convergence
when subsequently restricted to a shrinking circle. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Complex Real

/-- The log-gradient term vanishes at a finite-order zero, after the
true tangential arc-length factor z-ξ is included. -/
theorem jw_log_tangent_zero {C:ℂ→ℂ}{ξ:ℂ}{m:ℕ}{g:ℂ→ℂ}
    (hg:ContinuousAt g ξ)(hgNe:g ξ≠0)
    (hf:C=ᶠ[𝓝 ξ] (fun w=>(w-ξ)^m*g w)):
    Tendsto (fun z=>Real.log ‖C z‖*(C z*(I*(z-ξ))).im) (𝓝[≠] ξ) (𝓝 0):=by
  let p:=𝓝[≠] ξ
  let u (z:ℂ):ℝ:=‖z-ξ‖
  have huC:ContinuousAt u ξ:=(continuousAt_id.sub continuousAt_const).norm
  have hu:Tendsto u p (𝓝 (0:ℝ)):=by
    simpa [u] using huC.tendsto.mono_left nhdsWithin_le_nhds
  have hNe:∀ᶠz in p,z≠ξ:=self_mem_nhdsWithin
  have huP:∀ᶠz in p,u z∈Ioi (0:ℝ):=hNe.mono fun z hz=>norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have huGT:Tendsto u p (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.2 ⟨hu,huP⟩
  have hLogPow:Tendsto (fun z=>Real.log (u z)*(u z)^(m+1)) p (𝓝 0):=by
    have h:=tendsto_log_mul_rpow_nhdsGT_zero
      (r:=((m+1:ℕ):ℝ)) (by positivity)
    simpa only [Function.comp_def,Real.rpow_natCast] using h.comp huGT
  have hLogAbs:Tendsto (fun z=>|Real.log (u z)*(u z)^(m+1)|) p (𝓝 0):=by
    simpa only [Function.comp_def,abs_zero] using continuous_abs.continuousAt.tendsto.comp hLogPow
  have hPow:Tendsto (fun z=>(u z)^(m+1)) p (𝓝 0):=by
    simpa using hu.pow (m+1)
  have hgN:Tendsto (fun z=>‖g z‖) p (𝓝 ‖g ξ‖):=
    hg.norm.tendsto.mono_left nhdsWithin_le_nhds
  have hgLog:Tendsto (fun z=>Real.log ‖g z‖) p (𝓝 (Real.log ‖g ξ‖)):=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hgNe)).tendsto.comp hgN
  have hgLogAbs:Tendsto (fun z=>|Real.log ‖g z‖|) p (𝓝 |Real.log ‖g ξ‖|):=
    continuous_abs.continuousAt.tendsto.comp hgLog
  let B(z:ℂ):ℝ:=(m:ℝ)*|Real.log (u z)*(u z)^(m+1)| * ‖g z‖+
      |Real.log ‖g z‖| * (u z)^(m+1)*‖g z‖
  have hBT:Tendsto B p (𝓝 0):=by
    simpa [B] using ((hLogAbs.const_mul (m:ℝ)).mul hgN).add ((hgLogAbs.mul hPow).mul hgN)
  have hgP:∀ᶠz in 𝓝 ξ,g z≠0:=
    hg.eventually (isOpen_compl_singleton.mem_nhds hgNe)
  have hBd:∀ᶠz in p,‖Real.log ‖C z‖*(C z*(I*(z-ξ))).im‖≤B z:=by
    filter_upwards [hNe,hgP.filter_mono nhdsWithin_le_nhds,hf.filter_mono nhdsWithin_le_nhds]
      with z hz hgn hfac
    have huz:0<u z:=norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    have hN:‖C z‖=(u z)^m*‖g z‖:=by rw [hfac,norm_mul,norm_pow]
    have hL:Real.log ‖C z‖=(m:ℝ)*Real.log (u z)+Real.log ‖g z‖:=by
      rw [hN,Real.log_mul (pow_ne_zero _ huz.ne') (norm_ne_zero_iff.mpr hgn),Real.log_pow]
    have hT:‖C z*(I*(z-ξ))‖=(u z)^(m+1)*‖g z‖:=by
      rw [norm_mul,norm_mul,norm_I,one_mul,hN,pow_succ]
      change _*u z=_
      ring
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)).trans ?_
    rw [hL,hT]
    have hh:|(m:ℝ)*Real.log (u z)+Real.log ‖g z‖|≤
        (m:ℝ)*|Real.log (u z)|+|Real.log ‖g z‖|:=by
      simpa [abs_mul,abs_of_nonneg (show 0≤(m:ℝ) from Nat.cast_nonneg m)] using
        abs_add_le ((m:ℝ)*Real.log (u z)) (Real.log ‖g z‖)
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
    unfold B
    rw [abs_mul,abs_of_nonneg (pow_nonneg huz.le _)]
    ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hBd hBT)

/-- At a genuine finite-order critical zero, the actual Green form
on the scaled tangent I*(z-ξ) tends to -m*G(ξ). The factor 2π in the
whole-circle integral comes solely from the angle measure. -/
theorem jw_actual_critical_tangent_limit (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){ξ:ℂ}(hξ:ξ∉K)(γ:ℝ){m:ℕ}(hm:0<m)
    {g:ℂ→ℂ}(hg:AnalyticAt ℂ g ξ)(hgNe:g ξ≠0)
    (hf:jwCauchy μ K=ᶠ[𝓝 ξ] (fun w=>(w-ξ)^m*g w)):
    Tendsto (fun z=>jwActualGreenOneForm μ K γ z (I*(z-ξ))) (𝓝[≠] ξ)
      (𝓝 (-(m:ℝ)*(jwExteriorPotential μ K ξ+γ))) :=by
  let C:=jwCauchy μ K
  let H:=fun z=>jwCauchyDeriv μ K z/jwCauchy μ K z
  let G:=fun z=>jwExteriorPotential μ K z+γ
  have h1:=jw_log_tangent_zero hg.continuousAt hgNe hf
  have hHL:=jwCauchy_local_logderivative_order μ hK hξ hm hg hgNe hf
  have hIm:Tendsto (fun z=>(H z*(I*(z-ξ))).im) (𝓝[≠] ξ) (𝓝 (m:ℝ)):=by
    have hRe:Tendsto (fun z=>((z-ξ)*jwCauchyDeriv μ K z/C z).re)
        (𝓝[≠] ξ) (𝓝 (m:ℝ)):=by
      simpa only [C,Function.comp_def,Complex.natCast_re] using Complex.continuous_re.continuousAt.tendsto.comp hHL
    apply hRe.congr'
    exact Eventually.of_forall fun z=>by
      have he:H z*(I*(z-ξ))=I*((z-ξ)*jwCauchyDeriv μ K z/C z):=by unfold H;ring
      change ((z-ξ)*jwCauchyDeriv μ K z/C z).re=(H z*(I*(z-ξ))).im
      rw [he]
      simp
  obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK hξ
  have hG:ContinuousAt G ξ:=
    ((jwExteriorPotential_hasFDerivAt μ hK hδ hSep).add_const γ).continuousAt
  have hGT:Tendsto G (𝓝[≠] ξ) (𝓝 (G ξ)):=hG.tendsto.mono_left nhdsWithin_le_nhds
  have hResult: Tendsto (fun z=>Real.log ‖C z‖*(C z*(I*(z-ξ))).im-
      G z*(H z*(I*(z-ξ))).im) (𝓝[≠] ξ) (𝓝 (0-G ξ*(m:ℝ))):=h1.sub (hGT.mul hIm)
  have hEq:(fun z=>jwActualGreenOneForm μ K γ z (I*(z-ξ)))=
      (fun z=>Real.log ‖C z‖*(C z*(I*(z-ξ))).im-
      G z*(H z*(I*(z-ξ))).im):=by
    funext z
    rw [jwActualGreenOneForm,jwGreenOneForm_apply]
  rw [hEq]
  convert hResult using 1 <;> simp [G] <;> ring

end Caloric.Actual
