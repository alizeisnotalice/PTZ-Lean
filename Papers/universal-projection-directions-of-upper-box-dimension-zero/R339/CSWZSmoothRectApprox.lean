import R339.CSWZSmoothCellTests
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set Metric
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

def coordRectangle {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h:ℝ):Set E:=
  {x|∀i,basisCoord b i x∈Ico (a i) (a i+h)}

def coordBoundary {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ):Set E:=
  ⋃i:Fin d,((basisCoord b i)⁻¹' Icc (a i-δ) (a i+δ)) ∪
    ((basisCoord b i)⁻¹' Icc (a i+h-δ) (a i+h+δ))

lemma coordRectangle_measurable {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h:ℝ):MeasurableSet (coordRectangle b a h):=by
  have he:coordRectangle b a h=⋂i,(basisCoord b i)⁻¹' Ico (a i) (a i+h):=by ext x;simp [coordRectangle]
  rw [he]
  exact MeasurableSet.iInter fun i=>measurableSet_Ico.preimage (basisCoord b i).continuous.measurable

lemma coordBoundary_measurable {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ):MeasurableSet (coordBoundary b a h δ):=by
  unfold coordBoundary
  exact MeasurableSet.iUnion fun i=>(measurableSet_Icc.preimage (basisCoord b i).continuous.measurable).union
    (measurableSet_Icc.preimage (basisCoord b i).continuous.measurable)

def rectLower {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2):E→ℝ:=
  productBump (fun i=>a i+h/2) (fun i=>lowerIntervalBump (a i) h δ hδ hδh) ∘ b.repr
def rectUpper {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ):E→ℝ:=
  productBump (fun i=>a i+h/2) (fun i=>upperIntervalBump (a i) h δ hh hδ) ∘ b.repr

lemma rectLower_smooth {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2):
    ContDiff ℝ 3 (rectLower b a h δ hδ hδh):=
  (productBump_smooth _ _).comp b.repr.toContinuousLinearEquiv.contDiff
lemma rectUpper_smooth {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ):
    ContDiff ℝ 3 (rectUpper b a h δ hh hδ):=
  (productBump_smooth _ _).comp b.repr.toContinuousLinearEquiv.contDiff

lemma rectLower_bounds {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2)(x:E):
    0≤rectLower b a h δ hδ hδh x ∧ rectLower b a h δ hδ hδh x≤1:=
  ⟨productBump_nonneg _ _ _,productBump_le_one _ _ _⟩
lemma rectUpper_bounds {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ)(x:E):
    0≤rectUpper b a h δ hh hδ x ∧ rectUpper b a h δ hh hδ x≤1:=
  ⟨productBump_nonneg _ _ _,productBump_le_one _ _ _⟩

lemma rectLower_indicator_le {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hδ:0<δ)(hδh:δ<h/2)(x:E):
    rectLower b a h δ hδ hδh x≤(coordRectangle b a h).indicator (fun _:E=>1: E→ℝ) x:=by
  by_cases hx:x∈coordRectangle b a h
  · rw [Set.indicator_of_mem hx]
    exact (rectLower_bounds b a h δ hδ hδh x).2
  · rw [Set.indicator_of_notMem hx]
    have hi:∃i:Fin d,basisCoord b i x∉Ico (a i) (a i+h):=by
      by_contra! H
      exact hx H
    obtain ⟨i,hi⟩:=hi
    unfold rectLower productBump
    dsimp only [Function.comp_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (lowerIntervalBump_zero (a i) h δ hδ hδh _ (by rwa [←basisCoord_repr]))]

lemma rectUpper_indicator_ge {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ)(x:E):
    (coordRectangle b a h).indicator (fun _:E=>1: E→ℝ) x≤rectUpper b a h δ hh hδ x:=by
  by_cases hx:x∈coordRectangle b a h
  · rw [Set.indicator_of_mem hx]
    unfold rectUpper productBump
    dsimp only [Function.comp_apply]
    have H:∀i:Fin d,upperIntervalBump (a i) h δ hh hδ (b.repr x i)=1:=by
      intro i
      exact upperIntervalBump_one _ h δ hh hδ _ (by rw [←basisCoord_repr];exact hx i)
    simp [H]
  · rw [Set.indicator_of_notMem hx]
    exact (rectUpper_bounds b a h δ hh hδ x).1

lemma interval_bumps_equal_off {a h δ:ℝ}(hh:0<h)(hδ:0<δ)(hδh:δ<h/2)(x:ℝ)
    (h1:x∉Icc (a-δ) (a+δ))(h2:x∉Icc (a+h-δ) (a+h+δ)):
    upperIntervalBump a h δ hh hδ x=lowerIntervalBump a h δ hδ hδh x:=by
  by_cases hx:x∈Icc (a+δ) (a+h-δ)
  · rw [lowerIntervalBump_one _ _ _ _ _ _ hx,upperIntervalBump_one]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · have hOut:x∉Ioo (a-δ) (a+h+δ):=by
      intro hi
      apply hx
      exact ⟨by by_contra! H;exact h1 ⟨hi.1.le,H.le⟩,by by_contra! H;exact h2 ⟨H.le,hi.2.le⟩⟩
    have hOut':x∉Ico a (a+h):=by intro hi;apply hOut;exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
    rw [lowerIntervalBump_zero _ _ _ _ _ _ hOut',upperIntervalBump_zero _ _ _ _ _ _ hOut]

lemma rectTests_equal_off {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h δ:ℝ)
    (hh:0<h)(hδ:0<δ)(hδh:δ<h/2)(x:E)(hx:x∉coordBoundary b a h δ):
    rectUpper b a h δ hh hδ x=rectLower b a h δ hδ hδh x:=by
  unfold rectUpper rectLower productBump
  dsimp only [Function.comp_apply]
  apply Finset.prod_congr rfl
  intro i _
  apply interval_bumps_equal_off
  · intro hi
    exact hx (Set.mem_iUnion.mpr ⟨i,Or.inl (by rwa [←basisCoord_repr] at hi)⟩)
  · intro hi
    exact hx (Set.mem_iUnion.mpr ⟨i,Or.inr (by rwa [←basisCoord_repr] at hi)⟩)

/-- Derivative bounds uniform in every actual orthonormal frame.
The tests arise from one fixed coordinate box and the only
frame dependence is composition with a linear isometry. -/
theorem rectTests_uniform_third {d:ℕ}(a:Fin d→ℝ)(h δ:ℝ)(hh:0<h)(hδ:0<δ)(hδh:δ<h/2):
    ∃M:ℝ,0≤M∧∀b:OrthonormalBasis (Fin d) ℝ E,∀x:E,
      ‖iteratedFDeriv ℝ 3 (rectLower b a h δ hδ hδh) x‖≤M ∧
      ‖iteratedFDeriv ℝ 3 (rectUpper b a h δ hh hδ) x‖≤M:=by
  obtain ⟨M1,hM1,H1⟩:=productBump_third_bound (fun i=>a i+h/2) (fun i=>lowerIntervalBump (a i) h δ hδ hδh)
  obtain ⟨M2,hM2,H2⟩:=productBump_third_bound (fun i=>a i+h/2) (fun i=>upperIntervalBump (a i) h δ hh hδ)
  refine ⟨max M1 M2,hM1.trans (le_max_left _ _),?_⟩
  intro b x
  constructor
  · unfold rectLower
    rw [b.repr.norm_iteratedFDeriv_comp_right]
    exact (H1 _).trans (le_max_left _ _)
  · unfold rectUpper
    rw [b.repr.norm_iteratedFDeriv_comp_right]
    exact (H2 _).trans (le_max_right _ _)

end
end R339.CSWZ
