import R339.CSWZLindebergTaylor
namespace R339.CSWZ
open Set MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

def sameMoments₂ (μ ν:Measure E):Prop:=
  (∀L:E→L[ℝ]ℝ,(∫y,L y ∂μ)=∫y,L y ∂ν) ∧
  (∀Q:ContinuousMultilinearMap ℝ (fun _:Fin 2=>E) ℝ,
    (∫y,Q (fun _=>y) ∂μ)=∫y,Q (fun _=>y) ∂ν)

lemma moment_lower_integrable (μ:Measure E) [IsFiniteMeasure μ]
    (hμ:Integrable (fun y:E=>‖y‖^3) μ) (n:ℕ) (hn:n≤3):
    Integrable (fun y:E=>‖y‖^n) μ:=by
  refine ((integrable_const 1).add hμ).mono' (by fun_prop) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change ‖y‖^n≤1+‖y‖^3
  by_cases h:‖y‖≤1
  · linarith [pow_le_one₀ (norm_nonneg y) h (n:=n),show 0≤‖y‖^3 by positivity]
  · linarith [pow_le_pow_right₀ (le_of_not_ge h) hn]

lemma moment_linear_integrable (μ:Measure E) [IsFiniteMeasure μ]
    (hμ:Integrable (fun y:E=>‖y‖^3) μ) (L:E→L[ℝ]ℝ):
    Integrable (fun y=>L y) μ:=by
  have hI:=moment_lower_integrable μ hμ 1 (by omega)
  refine (hI.const_mul ‖L‖).mono' (by fun_prop) ?_
  filter_upwards with y
  simpa using L.le_opNorm y

lemma moment_quadratic_integrable (μ:Measure E) [IsFiniteMeasure μ]
    (hμ:Integrable (fun y:E=>‖y‖^3) μ) (Q:ContinuousMultilinearMap ℝ (fun _:Fin 2=>E) ℝ):
    Integrable (fun y=>Q (fun _=>y)) μ:=by
  have hI:=moment_lower_integrable μ hμ 2 (by omega)
  refine (hI.const_mul ‖Q‖).mono' ?_ ?_
  · exact (Q.cont.comp (continuous_pi fun _=>continuous_id)).aestronglyMeasurable
  · filter_upwards with y
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using Q.le_opNorm (fun _=>y)

/-- Exact Lindeberg replacement of one genuine probability law by
another with matching first and second moments. All lower moment
integrability follows from the actual finite third moment. -/
theorem lindeberg_step (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ:Integrable (fun y:E=>‖y‖^3) μ) (hν:Integrable (fun y:E=>‖y‖^3) ν)
    (hMom:sameMoments₂ μ ν) (f:E→ℝ) (hf:ContDiff ℝ 3 f) {M B:ℝ}
    (hM:∀x,‖iteratedFDeriv ℝ 3 f x‖≤M) (hB:∀x,|f x|≤B) (x:E):
    |(∫y,f (x+y) ∂μ)-∫y,f (x+y) ∂ν|≤M/2*((∫y,‖y‖^3 ∂μ)+∫y,‖y‖^3 ∂ν):=by
  have M0:0≤M:=(norm_nonneg _).trans (hM 0)
  let Q:=iteratedFDeriv ℝ 2 f x
  let L:=fderiv ℝ f x
  let R:=fun y:E=>f (x+y)-f x-L y-Q (fun _=>y)/2
  have hR:∀y,|R y|≤M/2*‖y‖^3:=by
    intro y
    have H:=lindeberg_taylor f hf hM x y
    change |R y|≤_
    unfold R L Q
    convert H using 1 <;> ring
  have hF:∀(ρ:Measure E),[IsFiniteMeasure ρ]→Integrable (fun y=>f (x+y)) ρ:=by
    intro ρ _
    refine (integrable_const B).mono' ((hf.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with y using hB (x+y)
  have hI:∀(ρ:Measure E),[IsProbabilityMeasure ρ]→Integrable (fun y:E=>‖y‖^3) ρ→
      Integrable R ρ ∧
      (∫y,R y ∂ρ)=(∫y,f (x+y) ∂ρ)-f x-(∫y,L y ∂ρ)-(∫y,Q (fun _=>y) ∂ρ)/2:=by
    intro ρ _ hρ
    have h1:=hF ρ
    have h2:=moment_linear_integrable ρ hρ L
    have h3:=moment_quadratic_integrable ρ hρ Q
    have h3':Integrable (fun y=>Q (fun _=>y)/2) ρ:=h3.div_const _
    refine ⟨(((h1.sub (integrable_const _)).sub h2).sub h3'),?_⟩
    have he1:(∫y,f (x+y)-f x ∂ρ)=(∫y,f (x+y) ∂ρ)-∫_:E,f x ∂ρ:=
      integral_sub h1 (integrable_const (f x))
    have he2:(∫y,f (x+y)-f x-L y ∂ρ)=(∫y,f (x+y)-f x ∂ρ)-∫y,L y ∂ρ:=
      integral_sub (h1.sub (integrable_const (f x))) h2
    have he3:(∫y,R y ∂ρ)=(∫y,f (x+y)-f x-L y ∂ρ)-(∫y,Q (fun _=>y)/2 ∂ρ):=
      integral_sub ((h1.sub (integrable_const (f x))).sub h2) h3'
    rw [he3,he2,he1,integral_const,integral_div]
    simp
  have hIμ:=hI μ hμ
  have hIν:=hI ν hν
  have hErr:∀(ρ:Measure E),[IsProbabilityMeasure ρ]→Integrable (fun y:E=>‖y‖^3) ρ→
      |∫y,R y ∂ρ|≤M/2*(∫y,‖y‖^3 ∂ρ):=by
    intro ρ _ hρ
    calc
      _≤∫y,|R y| ∂ρ:=abs_integral_le_integral_abs
      _≤∫y,M/2*‖y‖^3 ∂ρ:=integral_mono (hI ρ hρ).1.abs (hρ.const_mul _) hR
      _=_:=integral_const_mul ..
  have he:(∫y,f (x+y) ∂μ)-(∫y,f (x+y) ∂ν)=(∫y,R y ∂μ)-(∫y,R y ∂ν):=by
    rw [hIμ.2,hIν.2,hMom.1 L,hMom.2 Q]
    ring
  rw [he]
  calc
    _≤|∫y,R y ∂μ|+|∫y,R y ∂ν|:=abs_sub _ _
    _≤M/2*(∫y,‖y‖^3 ∂μ)+M/2*(∫y,‖y‖^3 ∂ν):=add_le_add (hErr μ hμ) (hErr ν hν)
    _=_:=by ring

end
end R339.CSWZ
