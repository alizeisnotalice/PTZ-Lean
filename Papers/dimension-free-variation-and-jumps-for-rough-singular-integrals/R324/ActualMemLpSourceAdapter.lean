import R324.ActualSourceTailAllLp
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {n:ℕ}
lemma actual_eLpNorm_moment {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ){p:ℝ}(hp:0<p):
    eLpNorm f (ENNReal.ofReal p) μ=(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ)^(1/p):=by
  rw [eLpNorm_eq_lintegral_rpow_enorm (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [←ofReal_norm_eq_enorm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
lemma actual_MemLp_moment_finite {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}{p:ℝ}(hp:0<p)
    (hf:MemLp f (ENNReal.ofReal p) μ):(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ)<⊤:=by
  have h:=hf.eLpNorm_lt_top
  rw [actual_eLpNorm_moment μ f hp] at h
  by_contra hn
  have hTop:(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ)=⊤:=top_le_iff.mp (le_of_not_gt hn)
  rw [hTop,ENNReal.top_rpow_of_pos (by positivity:0<1/p)] at h
  exact (lt_irrefl _ h)
lemma actual_MemLp_from_moment {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}{p:ℝ}(hp:0<p)
    (hmf:Measurable f)(hf:(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ)<⊤):MemLp f (ENNReal.ofReal p) μ:=by
  refine ⟨hmf.aestronglyMeasurable,?_⟩
  rw [actual_eLpNorm_moment μ f hp]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hf.ne
theorem R324_Theorem2_1_MemLp_eq2 {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hf:MemLp f (ENNReal.ofReal p) volume):
    (∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))^(1/p)+
      (∫⁻x,(sourceDisjointVariationSq (fun r=>actualAngularTail Ω f r x) q)^(p/2))^(1/p)+
      (⨆lam:{lam:ℝ // 0<lam},(∫⁻x,(ENNReal.ofReal (lam.val^2)*sourceDisjointJumpCount (fun r=>actualAngularTail Ω f r x) lam)^(p/2))^(1/p))
      ≤sourceNormCpq p q*ENNReal.ofReal (angularLuxemburgNorm Ω)*eLpNorm f (ENNReal.ofReal p) volume:=by
  rw [actual_eLpNorm_moment volume f (by linarith:0<p)]
  exact R324_Theorem2_1_eq2_all_p hp hq hmΩ hmf hZero hΩ (actual_MemLp_moment_finite (by linarith:0<p) hf)
/-- Arbitrary genuine Mathlib MemLp classes admit a measurable
representative with the exact published all-p inequality, measured
using the unchanged original eLpNorm. -/
theorem R324_Theorem2_1_MemLp_representative {p q:ℝ}(hp:1<p)(hq:2<q){Ω f:Vec (n+2)→ℂ}
    (hmΩ:Measurable Ω)(hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hf:MemLp f (ENNReal.ofReal p) volume):
    ∃g:Vec (n+2)→ℂ,Measurable g∧f=ᵐ[volume]g∧
      (∫⁻x,(actualFullAngularMaxSq Ω g x)^(p/2))^(1/p)+
      (∫⁻x,(sourceDisjointVariationSq (fun r=>actualAngularTail Ω g r x) q)^(p/2))^(1/p)+
      (⨆lam:{lam:ℝ // 0<lam},(∫⁻x,(ENNReal.ofReal (lam.val^2)*sourceDisjointJumpCount (fun r=>actualAngularTail Ω g r x) lam)^(p/2))^(1/p))
      ≤sourceNormCpq p q*ENNReal.ofReal (angularLuxemburgNorm Ω)*eLpNorm f (ENNReal.ofReal p) volume:=by
  let hmf:=hf.aestronglyMeasurable.aemeasurable
  let g:=hmf.mk f
  have he:f=ᵐ[volume]g:=hmf.ae_eq_mk
  have hmg:Measurable g:=hmf.measurable_mk
  have hG:MemLp g (ENNReal.ofReal p) volume:=⟨hmg.aestronglyMeasurable,by
    rw [←eLpNorm_congr_ae he];exact hf.eLpNorm_lt_top⟩
  refine ⟨g,hmg,he,?_⟩
  rw [eLpNorm_congr_ae he]
  exact R324_Theorem2_1_MemLp_eq2 hp hq hmΩ hmg hZero hΩ hG
end
end R324
