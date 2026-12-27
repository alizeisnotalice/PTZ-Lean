import Caloric.ActualJWCriticalResidue

/-! Uniform punctured limits yield limits of genuine circle averages.
In particular a critical zero of multiplicity m contributes exactly
-2π m G(ξ) to the positively oriented small-circle integral of the
actual Green form. The average has the normalization 1/(2π). -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jw_circleAverage_close_of_sphere {f:ℂ→ℝ}(hf:Measurable f)
    {ξ:ℂ}{r a ε:ℝ}(hε:0≤ε)
    (hBd:∀z∈sphere ξ |r|,|f z-a|≤ε):
    |Real.circleAverage f ξ r-a|≤ε:=by
  have hI:CircleIntegrable f ξ r:=by
    rw [CircleIntegrable,intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt two_pi_pos)]
    letI:IsFiniteMeasure ((volume:Measure ℝ).restrict (Ioc 0 (2*π))):=
      ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc];exact ENNReal.ofReal_lt_top⟩
    apply Integrable.of_bound (hf.comp (continuous_circleMap ξ r).measurable).aestronglyMeasurable (ε+|a|)
    exact ae_of_all _ fun θ=>by
      have h:=hBd (circleMap ξ r θ) (circleMap_mem_sphere' ξ r θ)
      change ‖f (circleMap ξ r θ)‖≤ε+|a|
      rw [Real.norm_eq_abs]
      have hTri:=abs_add_le (f (circleMap ξ r θ)-a) a
      rw [sub_add_cancel] at hTri
      linarith
  have hUp:Real.circleAverage f ξ r≤a+ε:=
    Real.circleAverage_mono_on_of_le_circle hI (fun z hz=>by
      have h:=(abs_le.mp (hBd z hz)).2
      linarith)
  have hLo:a-ε≤Real.circleAverage f ξ r:=by
    rw [←Real.circleAverage_const (a-ε) ξ r]
    have hConst:CircleIntegrable (fun _=>a-ε) ξ r:=by
      unfold CircleIntegrable;exact intervalIntegrable_const
    apply Real.circleAverage_mono hConst hI
    intro z hz
    have h:=(abs_le.mp (hBd z hz)).1
    linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem jw_circleAverage_punctured_limit {f:ℂ→ℝ}(hf:Measurable f)
    {ξ:ℂ}{a:ℝ}(hlim:Tendsto f (𝓝[≠] ξ) (𝓝 a)):
    Tendsto (fun r:ℝ=>Real.circleAverage f ξ r) (𝓝[>] (0:ℝ)) (𝓝 a):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hSmall:∀ᶠz in 𝓝[≠] ξ,|f z-a|<ε/2:=by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hlim (ε/2) (half_pos hε))
  obtain ⟨δ,hδ,hMetric⟩:=Metric.mem_nhdsWithin_iff.mp hSmall
  have hρ0:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),r∈Ioi (0:ℝ):=self_mem_nhdsWithin
  have hρ1:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),r<δ:=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  have hρ:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),0<r∧r<δ:=hρ0.and hρ1
  filter_upwards [hρ] with r hr
  have hrp:0<r:=hr.1
  have hSphere:∀z∈sphere ξ |r|,|f z-a|≤ε/2:=by
    intro z hz
    have hdist:=mem_sphere.mp hz
    rw [abs_of_pos hrp] at hdist
    have hn:z≠ξ:=by
      intro he
      rw [he,dist_self] at hdist
      linarith
    exact le_of_lt (hMetric ⟨mem_ball.mpr (hdist.trans_lt hr.2),hn⟩)
  rw [Real.dist_eq]
  exact (jw_circleAverage_close_of_sphere hf (by positivity) hSphere).trans_lt (by linarith)

theorem jw_actual_critical_tangent_measurable (μ:Measure ℂ)[IsFiniteMeasure μ]
    (K:Set ℂ)(γ:ℝ)(ξ:ℂ):
    Measurable (fun z=>jwActualGreenOneForm μ K γ z (I*(z-ξ))):=by
  have hC:=jwCauchy_measurable μ K
  have hC':=jwCauchyDeriv_measurable μ K
  have hT:Measurable (fun z:ℂ=>I*(z-ξ)):=
    measurable_const.mul (measurable_id.sub_const ξ)
  have hE: (fun z=>jwActualGreenOneForm μ K γ z (I*(z-ξ))) =
      (fun z=>Real.log ‖jwCauchy μ K z‖ * (jwCauchy μ K z*(I*(z-ξ))).im -
        (jwExteriorPotential μ K z+γ)*
          ((jwCauchyDeriv μ K z/jwCauchy μ K z)*(I*(z-ξ))).im):=by
    funext z
    rw [jwActualGreenOneForm,jwGreenOneForm_apply]
  rw [hE]
  exact ((Real.measurable_log.comp hC.norm).mul
      (Complex.continuous_im.measurable.comp (hC.mul hT))).sub
    (((jwExteriorPotential_measurable μ K).add_const γ).mul
      (Complex.continuous_im.measurable.comp ((hC'.div hC).mul hT)))

theorem jw_actual_critical_circle_limit (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){ξ:ℂ}(hξ:ξ∉K)(γ:ℝ){m:ℕ}(hm:0<m)
    {g:ℂ→ℂ}(hg:AnalyticAt ℂ g ξ)(hgNe:g ξ≠0)
    (hf:jwCauchy μ K=ᶠ[𝓝 ξ] (fun w=>(w-ξ)^m*g w)):
    Tendsto (fun r:ℝ=>Real.circleAverage
      (fun z=>jwActualGreenOneForm μ K γ z (I*(z-ξ))) ξ r) (𝓝[>] (0:ℝ))
      (𝓝 (-(m:ℝ)*(jwExteriorPotential μ K ξ+γ))) :=
  jw_circleAverage_punctured_limit (jw_actual_critical_tangent_measurable μ K γ ξ)
    (jw_actual_critical_tangent_limit μ hK hξ γ hm hg hgNe hf)

end Caloric.Actual
