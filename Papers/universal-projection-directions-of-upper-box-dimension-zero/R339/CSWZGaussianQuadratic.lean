import R339.CSWZGaussianMoments
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma moment_linear_square_integrable (μ:Measure E)[IsProbabilityMeasure μ]
    (hμ:Integrable (fun x:E=>‖x‖^3) μ)(L:E→L[ℝ]ℝ):
    Integrable (fun x=>(L x)^2) μ:=by
  refine ((moment_lower_integrable μ hμ 2 (by omega)).const_mul (‖L‖^2)).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←mul_pow]
  simpa [Real.norm_eq_abs,sq_abs] using (pow_le_pow_left₀ (norm_nonneg (L x)) (L.le_opNorm x) 2)

lemma moment_cross_integrable (μ:Measure E)[IsProbabilityMeasure μ]
    (hμ:Integrable (fun x:E=>‖x‖^3) μ)(L K:E→L[ℝ]ℝ):
    Integrable (fun x=>L x*K x) μ:=by
  have H:=(((moment_linear_square_integrable μ hμ (L+K)).sub (moment_linear_square_integrable μ hμ L)).sub
    (moment_linear_square_integrable μ hμ K)).div_const 2
  apply H.congr
  filter_upwards with x
  dsimp only [Pi.sub_apply,ContinuousLinearMap.add_apply]
  ring

lemma cross_moment_matching (μ ν:Measure E)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (hμ:Integrable (fun x:E=>‖x‖^3) μ)(hν:Integrable (fun x:E=>‖x‖^3) ν)
    (hM:∀L:E→L[ℝ]ℝ,(∫x,(L x)^2 ∂μ)=∫x,(L x)^2 ∂ν)(L K:E→L[ℝ]ℝ):
    (∫x,L x*K x ∂μ)=∫x,L x*K x ∂ν:=by
  have H:∀ρ:Measure E,[IsProbabilityMeasure ρ]→Integrable (fun x:E=>‖x‖^3) ρ→
      (∫x,L x*K x ∂ρ)=((∫x,((L+K) x)^2 ∂ρ)-(∫x,(L x)^2 ∂ρ)-(∫x,(K x)^2 ∂ρ))/2:=by
    intro ρ _ hρ
    have he:∀x:E,L x*K x=(((L+K) x)^2-(L x)^2-(K x)^2)/2:=by intro x;simp only [ContinuousLinearMap.add_apply];ring
    simp_rw [he]
    have h1:=moment_linear_square_integrable ρ hρ (L+K)
    have h2:=moment_linear_square_integrable ρ hρ L
    have h3:=moment_linear_square_integrable ρ hρ K
    have he1:(∫x,(L+K) x^2-L x^2 ∂ρ)=(∫x,(L+K) x^2 ∂ρ)-(∫x,L x^2 ∂ρ):=integral_sub h1 h2
    have he2:(∫x,(L+K) x^2-L x^2-K x^2 ∂ρ)=(∫x,(L+K) x^2-L x^2 ∂ρ)-(∫x,K x^2 ∂ρ):=integral_sub (h1.sub h2) h3
    rw [integral_div,he2,he1]
  rw [H μ hμ,H ν hν,hM (L+K),hM L,hM K]

lemma quadratic_basis_expansion {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (Q:ContinuousMultilinearMap ℝ (fun _:Fin 2=>E) ℝ)(x:E):
    Q (fun _=>x)=∑r:Fin 2→Fin d,basisCoord b (r 0) x*basisCoord b (r 1) x*Q (fun i=>b (r i)):=by
  have he:(fun _:Fin 2=>x)=(fun _:Fin 2=>∑i,b.repr x i • b i):=by simp [b.sum_repr]
  rw [he,Q.map_sum (g:=fun (_:Fin 2) i=>b.repr x i • b i)]
  apply Finset.sum_congr rfl
  intro r _
  rw [Q.map_smul_univ,Fin.prod_univ_two,smul_eq_mul,basisCoord_repr,basisCoord_repr]

/-- Matching all genuine real linear first and second moments
is enough for the full multilinear Taylor replacement; this is
proved via polarization and an actual orthonormal basis. -/
theorem dual_to_multilinear_moments {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(μ ν:Measure E)
    [IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (hμ:Integrable (fun x:E=>‖x‖^3) μ)(hν:Integrable (fun x:E=>‖x‖^3) ν)
    (h1:∀L:E→L[ℝ]ℝ,(∫x,L x ∂μ)=∫x,L x ∂ν)
    (h2:∀L:E→L[ℝ]ℝ,(∫x,(L x)^2 ∂μ)=∫x,(L x)^2 ∂ν):
    sameMoments₂ μ ν:=by
  refine ⟨h1,?_⟩
  intro Q
  simp_rw [quadratic_basis_expansion b Q]
  rw [integral_finset_sum _ (fun r _=>(moment_cross_integrable μ hμ (basisCoord b (r 0)) (basisCoord b (r 1))).mul_const _),
      integral_finset_sum _ (fun r _=>(moment_cross_integrable ν hν (basisCoord b (r 0)) (basisCoord b (r 1))).mul_const _)]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_mul_const,integral_mul_const,cross_moment_matching μ ν hμ hν h2]

/-- The actual finite centered law and the actual Gaussian law
constructed from its atoms have exactly matching all first and
second Taylor moments, with third moments genuinely integrable. -/
theorem finite_gaussian_match {I:Type*}{d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1):
    let Y:=fun i=>X i-finiteMean S w X
    let μ:=finiteLaw S w Y
    let ν:=gaussianFinite S w Y
    sameMoments₂ μ ν:=by
  dsimp only
  let Y:=fun i=>X i-finiteMean S w X
  let μ:=finiteLaw S w Y
  let ν:=gaussianFinite S w Y
  haveI:IsProbabilityMeasure μ:=finiteLaw_probability S w Y hw hS
  haveI:IsGaussian ν:=gaussianFinite_gaussian S w Y
  haveI:IsProbabilityMeasure ν:=inferInstance
  have hμ:=finiteLaw_integrable S w Y (fun x:E=>‖x‖^3)
  have hν:=gaussian_norm_cube_integrable b ν
  obtain ⟨h1,h2⟩:=finite_gaussian_dual_matching S w X hw hS
  exact dual_to_multilinear_moments b μ ν hμ hν h1 h2

end
end R339.CSWZ
