import Caloric.ActualJWTwoCircleGeometry
/-! True local killed-disk outer-return comparison without a
normal derivative of the killed Green function. The actual
unobstructed disk exit law splits into the direct outer-circle
exit and the path that first hits the small obstacle and then
continues in the unobstructed disk. Uniform pointwise Poisson
measure bounds and local absorption comparison suffice.
Source-only. -/
noncomputable section
open scoped ENNReal Classical MeasureTheory
namespace Caloric.Actual
open Set Metric MeasureTheory

theorem jwInner_exit_subtraction
    {K E:Set (Spatial 2)}(hK:IsClosed K)(hE:MeasurableSet E)
    {r R:ℝ}(hKsmall:K⊆ball 0 r)(hrR:r<R)
    {x:Spatial 2}(hx:x∈sphere 0 r):
    jwHitProb (ball 0 R) E x=
      ((harmonicMeasure (jwInsideDomain K R) x).restrict (sphere 0 R) E).toReal+
      ∫z in K,jwHitProb (ball 0 R) E z∂harmonicMeasure (jwInsideDomain K R) x:=by
  have hD:=jwInsideDomain_open hK R
  have hR0:0≤max R 0:=le_max_right _ _
  have hDc:(jwInsideDomain K R)ᶜ.Nonempty:=by
    obtain ⟨w,hw⟩:=exists_norm_eq (Spatial 2) hR0
    refine ⟨w,?_⟩
    intro hh
    exact (not_lt_of_ge (le_max_left R 0)) (by simpa [mem_ball,dist_zero_right,hw] using hh.1)
  have hDisj:Disjoint (sphere (0:Spatial 2) R) K:=by
    apply Set.disjoint_left.mpr
    intro z hz hs
    have ht:=Metric.mem_ball.mp (hKsmall hs)
    rw [Metric.mem_sphere.mp hz] at ht
    linarith
  have h:=jwHitProb_nested_two_piece hD hDc isOpen_ball
    (show jwInsideDomain K R⊆ball 0 R from sdiff_subset) x hE
    isClosed_sphere.measurableSet hK.measurableSet hDisj
    (fun z hz hball=>(Metric.mem_ball.mp hball).ne (Metric.mem_sphere.mp hz))
    (measure_mono_null
      (compl_subset_compl.mpr (by simpa [union_comm] using jwInsideDomain_frontier hK R))
      (harmonicMeasure_frontier_full hD (jwMidcircle_mem_inside hKsmall hrR hx)))
  rw [Measure.restrict_apply hE]
  exact h

/-- True absorption-weighted comparison on every Borel part of
the outer circle. The only input beyond local hit probabilities
is the *unobstructed* disk exit measure relative to its reference
measure, bounded at every point of the small obstacles. -/
theorem jw_actual_local_return_domination
    {K B:Set (Spatial 2)}(hK:IsClosed K)(hB:IsClosed B)
    {r R:ℝ}(hrR:r<R)
    (hKsmall:K⊆ball 0 r)(hBsmall:B⊆ball 0 r)
    (ν:Measure (Spatial 2)){qlo qhi:ℝ}
    (hLow:∀z∈K,∀E: Set (Spatial 2),MeasurableSet E→
      qlo*(ν E).toReal≤jwHitProb (ball 0 R) E z)
    (hHigh:∀z∈B,∀E: Set (Spatial 2),MeasurableSet E→
      jwHitProb (ball 0 R) E z≤qhi*(ν E).toReal)
    {x:Spatial 2}(hx:x∈sphere 0 r)
    (hAbs:qhi*jwHitProb (jwInsideDomain B R) B x≤
      qlo*jwHitProb (jwInsideDomain K R) K x):
    (harmonicMeasure (jwInsideDomain K R) x).restrict (sphere 0 R)≤
      (harmonicMeasure (jwInsideDomain B R) x).restrict (sphere 0 R):=by
  apply Measure.le_iff.mpr
  intro E hE
  let μK:=harmonicMeasure (jwInsideDomain K R) x
  let μB:=harmonicMeasure (jwInsideDomain B R) x
  letI:IsFiniteMeasure μK:=harmonicMeasure_finite (jwInsideDomain_open hK R) x
  letI:IsFiniteMeasure μB:=harmonicMeasure_finite (jwInsideDomain_open hB R) x
  let f:=jwHitProb (ball (0:Spatial 2) R) E
  have hiK:Integrable f μK:=jwHitProb_integrable isOpen_ball hE μK
  have hiB:Integrable f μB:=jwHitProb_integrable isOpen_ball hE μB
  have hILow:(∫z in K,(qlo*(ν E).toReal:ℝ)∂μK)≤∫z in K,f z∂μK:=
    integral_mono_ae (integrable_const _) hiK.integrableOn
      ((ae_restrict_mem hK.measurableSet).mono fun z hz=>hLow z hz E hE)
  have hIHigh:(∫z in B,f z∂μB)≤∫z in B,(qhi*(ν E).toReal:ℝ)∂μB:=
    integral_mono_ae hiB.integrableOn (integrable_const _)
      ((ae_restrict_mem hB.measurableSet).mono fun z hz=>hHigh z hz E hE)
  rw [integral_const,MeasureTheory.measureReal_def,Measure.restrict_apply_univ,
    smul_eq_mul] at hILow hIHigh
  have hProd:=mul_le_mul_of_nonneg_right hAbs (ENNReal.toReal_nonneg (a:=ν E))
  have hInt:(∫z in B,f z∂μB)≤∫z in K,f z∂μK:=by
    change qhi*(μB B).toReal*(ν E).toReal≤qlo*(μK K).toReal*(ν E).toReal at hProd
    nlinarith [hILow,hIHigh,hProd]
  have hEqK:=jwInner_exit_subtraction hK hE hKsmall hrR hx
  have hEqB:=jwInner_exit_subtraction hB hE hBsmall hrR hx
  change μK.restrict (sphere 0 R) E≤μB.restrict (sphere 0 R) E
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μK.restrict (sphere 0 R) E).toReal≤(μB.restrict (sphere 0 R) E).toReal
  nlinarith [hEqK,hEqB,hInt]

#print axioms jwInner_exit_subtraction
#print axioms jw_actual_local_return_domination
end Caloric.Actual
