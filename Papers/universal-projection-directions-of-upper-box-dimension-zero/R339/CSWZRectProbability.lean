import R339.CSWZSmoothRectApprox
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

lemma gaussianProduct_coord_set {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(i:Fin d)
    (s:Set ℝ)(hs:MeasurableSet s):
    gaussianProduct b v ((basisCoord b i)⁻¹' s)=gaussianReal 0 (v i).toNNReal s:=by
  let S:=fun j:Fin d=>if j=i then s else Set.univ
  have hS:∀j,MeasurableSet (S j):=by intro j;unfold S;split <;> simp [hs]
  have he:((basisCoord b i)⁻¹' s)={x|∀j,basisCoord b j x∈S j}:=by
    ext x
    constructor
    · intro hx j
      by_cases h:j=i
      · subst j;simpa [S] using hx
      · simp [S,h]
    · intro hx
      simpa [S] using hx i
  rw [he,gaussianProduct_rectangle b v S hS]
  have hProd:∀j:Fin d,gaussianReal 0 (v j).toNNReal (S j)=if j=i then gaussianReal 0 (v i).toNNReal s else 1:=by
    intro j;by_cases h:j=i <;> simp [S,h]
  simp_rw [hProd]
  simp

lemma gaussian_coord_boundary_bound {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(a:Fin d→ℝ)(h δ η:ℝ)
    (hη:0<η)(hδ:0≤δ)(hδsmall:δ≤η/2)(ha:∀i,η≤|a i|)(hb:∀i,η≤|a i+h|):
    (gaussianProduct b v).real (coordBoundary b a h δ)≤8*(d:ℝ)*δ/η:=by
  let ν:=gaussianProduct b v
  unfold coordBoundary
  calc
    _≤∑i:Fin d,ν.real (((basisCoord b i)⁻¹' Icc (a i-δ) (a i+δ)) ∪ ((basisCoord b i)⁻¹' Icc (a i+h-δ) (a i+h+δ))):=measureReal_iUnion_fintype_le _
    _≤∑i:Fin d,(ν.real ((basisCoord b i)⁻¹' Icc (a i-δ) (a i+δ))+ν.real ((basisCoord b i)⁻¹' Icc (a i+h-δ) (a i+h+δ))):=Finset.sum_le_sum fun i _=>measureReal_union_le _ _
    _≤∑_i:Fin d,(4*δ/η+4*δ/η):=by
      apply Finset.sum_le_sum
      intro i hi
      unfold Measure.real ν
      rw [gaussianProduct_coord_set b v i _ measurableSet_Icc,gaussianProduct_coord_set b v i _ measurableSet_Icc]
      exact add_le_add (gaussian_boundary_strip _ hη (ha i) hδ hδsmall) (gaussian_boundary_strip _ hη (hb i) hδ hδsmall)
    _=_:=by simp;ring

lemma integrable_rectLower {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2)
    (μ:Measure E)[IsFiniteMeasure μ]:Integrable (rectLower b a h δ hδ hδh) μ:=by
  refine (integrable_const 1).mono' (rectLower_smooth b a h δ hδ hδh).continuous.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (rectLower_bounds b a h δ hδ hδh x).1]
  exact (rectLower_bounds b a h δ hδ hδh x).2
lemma integrable_rectUpper {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ)
    (μ:Measure E)[IsFiniteMeasure μ]:Integrable (rectUpper b a h δ hh hδ) μ:=by
  refine (integrable_const 1).mono' (rectUpper_smooth b a h δ hh hδ).continuous.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (rectUpper_bounds b a h δ hh hδ x).1]
  exact (rectUpper_bounds b a h δ hh hδ x).2

lemma rectTest_integral_sandwich {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)
    (hh:0<h)(hδ:0<δ)(hδh:δ<h/2)(μ:Measure E)[IsProbabilityMeasure μ]:
    (∫x,rectLower b a h δ hδ hδh x ∂μ)≤μ.real (coordRectangle b a h) ∧
      μ.real (coordRectangle b a h)≤∫x,rectUpper b a h δ hh hδ x ∂μ:=by
  let C:=coordRectangle b a h
  have hC:MeasurableSet C:=coordRectangle_measurable b a h
  have hI:Integrable (C.indicator (fun _:E=>1: E→ℝ)) μ:=(integrable_const 1).indicator hC
  have he:(∫x,C.indicator (fun _:E=>1: E→ℝ) x ∂μ)=μ.real C:=by rw [integral_indicator hC,setIntegral_const,smul_eq_mul,mul_one]
  constructor
  · rw [←he]
    exact integral_mono (integrable_rectLower b a h δ hδ hδh μ) hI (rectLower_indicator_le b a h δ hδ hδh)
  · rw [←he]
    exact integral_mono hI (integrable_rectUpper b a h δ hh hδ μ) (rectUpper_indicator_ge b a h δ hh hδ)

lemma rectTest_integral_difference {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)
    (hh:0<h)(hδ:0<δ)(hδh:δ<h/2)(μ:Measure E)[IsProbabilityMeasure μ]:
    (∫x,rectUpper b a h δ hh hδ x ∂μ)-(∫x,rectLower b a h δ hδ hδh x ∂μ)≤μ.real (coordBoundary b a h δ):=by
  let S:=coordBoundary b a h δ
  have hS:MeasurableSet S:=coordBoundary_measurable b a h δ
  have hI:Integrable (S.indicator (fun _:E=>1: E→ℝ)) μ:=(integrable_const 1).indicator hS
  have he:(∫x,S.indicator (fun _:E=>1: E→ℝ) x ∂μ)=μ.real S:=by rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  rw [←integral_sub (integrable_rectUpper b a h δ hh hδ μ) (integrable_rectLower b a h δ hδ hδh μ),←he]
  refine integral_mono ((integrable_rectUpper b a h δ hh hδ μ).sub (integrable_rectLower b a h δ hδ hδh μ)) hI ?_
  intro x
  change rectUpper b a h δ hh hδ x-rectLower b a h δ hδ hδh x≤S.indicator (fun _:E=>1: E→ℝ) x
  by_cases hx:x∈S
  · rw [Set.indicator_of_mem hx]
    linarith [(rectUpper_bounds b a h δ hh hδ x).2,(rectLower_bounds b a h δ hδ hδh x).1]
  · rw [Set.indicator_of_notMem hx,rectTests_equal_off b a h δ hh hδ hδh x hx,sub_self]

/-- Actual rectangle-probability comparison. The only analytic
error is the two explicit smooth-test differences from Lindeberg;
the variance-uniform boundary error is rigorously derived. -/
theorem rectProbability_compare {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(a:Fin d→ℝ)(h δ η:ℝ)
    (hh:0<h)(hδ:0<δ)(hδh:δ<h/2)(hη:0<η)(hδsmall:δ≤η/2)(ha:∀i,η≤|a i|)(hb:∀i,η≤|a i+h|)
    (μ:Measure E)[IsProbabilityMeasure μ]{ε:ℝ}
    (hL:|(∫x,rectLower b a h δ hδ hδh x ∂μ)-(∫x,rectLower b a h δ hδ hδh x ∂gaussianProduct b v)|≤ε)
    (hU:|(∫x,rectUpper b a h δ hh hδ x ∂μ)-(∫x,rectUpper b a h δ hh hδ x ∂gaussianProduct b v)|≤ε):
    |μ.real (coordRectangle b a h)-(gaussianProduct b v).real (coordRectangle b a h)|≤ε+8*(d:ℝ)*δ/η:=by
  let ν:=gaussianProduct b v
  have H1:=rectTest_integral_sandwich b a h δ hh hδ hδh μ
  have H2:=rectTest_integral_sandwich b a h δ hh hδ hδh ν
  have H3:=rectTest_integral_difference b a h δ hh hδ hδh ν
  have H4:=gaussian_coord_boundary_bound b v a h δ η hη hδ.le hδsmall ha hb
  rw [abs_le] at hL hU ⊢
  exact ⟨by linarith [H1.1,H1.2,H2.1,H2.2,H3,H4,hL.1,hU.1],
    by linarith [H1.1,H1.2,H2.1,H2.2,H3,H4,hL.2,hU.2]⟩

end
end R339.CSWZ
