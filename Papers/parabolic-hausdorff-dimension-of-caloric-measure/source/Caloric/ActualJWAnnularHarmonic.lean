import Caloric.ActualJWUnitDiskAbsorption
import Caloric.ActualPlanarPoissonMeasure
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! Annular log barrier by the actual bounded harmonic exit identity,
allowing a true capacity-null exceptional inner circle. Unlike an
assumed continuous boundary condition, the local normal boundary
control will be a conclusion of the genuine equilibrium law. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxHeartbeats 1500000

def jwAnnulus (c:ℂ)(r R:ℝ):Set ℂ:=ball c R\closedBall c r

theorem jwAnnulus_open (c:ℂ)(r R:ℝ):IsOpen (jwAnnulus c r R):=
  isOpen_ball.sdiff isClosed_closedBall

theorem jwAnnulus_bounded (c:ℂ)(r R:ℝ):Bornology.IsBounded (jwAnnulus c r R):=
  isBounded_ball.subset diff_subset

theorem jwAnnulus_mem (c z:ℂ)(r R:ℝ):
    z∈jwAnnulus c r R ↔ r<‖z-c‖ ∧ ‖z-c‖<R:=by
  simp [jwAnnulus,mem_ball,mem_closedBall,dist_eq_norm,not_le,and_comm]

theorem jwAnnulus_closure_bounds (c:ℂ)(r R:ℝ):
    closure (jwAnnulus c r R)⊆{z|r≤‖z-c‖ ∧ ‖z-c‖≤R}:=by
  apply closure_minimal
  · intro z hz
    have h:=(jwAnnulus_mem c z r R).mp hz
    exact ⟨h.1.le,h.2.le⟩
  · exact (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)).inter
      (isClosed_le ((continuous_id.sub continuous_const).norm) continuous_const)

theorem jwAnnulus_frontier_subset (c:ℂ)(r R:ℝ):
    frontier (jwAnnulus c r R)⊆sphere c r∪sphere c R:=by
  intro z hz
  rw [frontier,(jwAnnulus_open c r R).interior_eq] at hz
  have hb:=jwAnnulus_closure_bounds c r R hz.1
  rcases eq_or_lt_of_le hb.1 with he|hl
  · exact Or.inl (by simpa [mem_sphere,dist_eq_norm] using he.symm)
  rcases eq_or_lt_of_le hb.2 with he|hu
  · exact Or.inr (by simpa [mem_sphere,dist_eq_norm] using he)
  exact (hz.2 ((jwAnnulus_mem c z r R).mpr ⟨hl,hu⟩)).elim

def jwAnnularProfile (c:ℂ)(r R:ℝ)(z:ℂ):ℝ:=
  (Real.log ‖z-c‖-Real.log r)/(Real.log R-Real.log r)

theorem jwAnnularProfile_harmonic (c:ℂ){r R:ℝ}(hr:0<r)(hR:r<R):
    HarmonicOnNhd (jwAnnularProfile c r R) (jwAnnulus c r R):=by
  intro z hz
  have hh:=(jwAnnulus_mem c z r R).mp hz
  have hzNe:z-c≠0:=norm_ne_zero_iff.mp (ne_of_gt (hr.trans hh.1))
  have hL: HarmonicAt (fun w:ℂ=>Real.log ‖w-c‖) z:=
    (show AnalyticAt ℂ (fun w:ℂ=>w-c) z by fun_prop).harmonicAt_log_norm hzNe
  have hH:=(hL.sub (harmonicAt_const (Real.log r))).const_smul
    (c:=(Real.log R-Real.log r)⁻¹)
  have he:jwAnnularProfile c r R=(Real.log R-Real.log r)⁻¹ •
    (fun w:ℂ=>Real.log ‖w-c‖-Real.log r):=by
    funext w
    simp only [jwAnnularProfile,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rwa [he]

theorem jwAnnularProfile_range (c:ℂ){r R:ℝ}(hr:0<r)(hR:r<R){z:ℂ}
    (hz:z∈jwAnnulus c r R):0≤jwAnnularProfile c r R z ∧ jwAnnularProfile c r R z≤1:=by
  have hh:=(jwAnnulus_mem c z r R).mp hz
  have hDen:0<Real.log R-Real.log r:=sub_pos.mpr (Real.log_lt_log hr hR)
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hr hh.1.le)) hDen.le
  · apply (div_le_one hDen).mpr
    exact sub_le_sub_right (Real.log_le_log (hr.trans hh.1) hh.2.le) _

theorem jwAnnularProfile_limit (c:ℂ){r R:ℝ}(hr:0<r)(hR:r<R){y:ℂ}
    (hy:y∈sphere c r∪sphere c R):
    Tendsto (jwAnnularProfile c r R) (𝓝[jwAnnulus c r R] y)
      (𝓝 ((sphere c R).indicator (fun _=> (1:ℝ)) y)):=by
  have hDen:0<Real.log R-Real.log r:=sub_pos.mpr (Real.log_lt_log hr hR)
  have hN:‖y-c‖≠0:=by
    rcases hy with hy|hy
    · rw [show ‖y-c‖=r by simpa [mem_sphere,dist_eq_norm] using hy]
      exact hr.ne'
    · rw [show ‖y-c‖=R by simpa [mem_sphere,dist_eq_norm] using hy]
      exact (hr.trans hR).ne'
  have hNormC:ContinuousAt (fun w:ℂ=>‖w-c‖) y:=
    (continuous_id.sub continuous_const).norm.continuousAt
  have hLog:ContinuousAt (fun w:ℂ=>Real.log ‖w-c‖) y:=
    ContinuousAt.comp (f:=fun w:ℂ=>‖w-c‖) (g:=Real.log) (Real.continuousAt_log hN) hNormC
  have hC:ContinuousAt (jwAnnularProfile c r R) y:=
    (hLog.sub continuousAt_const).div_const _
  have hEq:jwAnnularProfile c r R y=(sphere c R).indicator (fun _=> (1:ℝ)) y:=by
    rcases hy with hy|hy
    · have hNr:‖y-c‖=r:=by simpa [mem_sphere,dist_eq_norm] using hy
      have hn:y∉sphere c R:=by
        intro hh;have hRR:‖y-c‖=R:=by simpa [mem_sphere,dist_eq_norm] using hh
        linarith
      simp [jwAnnularProfile,hNr,Set.indicator_of_notMem hn]
    · have hNR:‖y-c‖=R:=by simpa [mem_sphere,dist_eq_norm] using hy
      simp [jwAnnularProfile,hNR,Set.indicator_of_mem hy,hDen.ne']
  rw [←hEq]
  exact hC.continuousWithinAt

theorem jwAnnularProfile_actual_exit (c:ℂ){r R:ℝ}(hr:0<r)(hR:r<R){z:ℂ}
    (hz:z∈jwAnnulus c r R):
    jwAnnularProfile c r R z=(complexBrownianMeasure (jwAnnulus c r R) z).real (sphere c R):=by
  let D:=jwAnnulus c r R
  let ω:=complexBrownianMeasure D z
  have hf:Measurable ((sphere c R).indicator (fun _=> (1:ℝ))):=
    measurable_const.indicator isClosed_sphere.measurableSet
  have hLim:∀ᵐy∂ω,Tendsto (jwAnnularProfile c r R) (𝓝[D] y)
      (𝓝 ((sphere c R).indicator (fun _=> (1:ℝ)) y)):=by
    filter_upwards [ae_iff.mpr (complexBrownianMeasure_frontier (jwAnnulus_open c r R) hz)] with y hy
    exact jwAnnularProfile_limit c hr hR (jwAnnulus_frontier_subset c r R hy)
  have hBound:∀w∈D,‖jwAnnularProfile c r R w‖≤1:=by
    intro w hw
    have hRng:=jwAnnularProfile_range c hr hR hw
    rw [Real.norm_of_nonneg hRng.1]
    exact hRng.2
  rw [actual_complex_harmonic_exit_integral (jwAnnulus_open c r R)
    (jwAnnulus_bounded c r R) (jwAnnularProfile_harmonic c hr hR) (by norm_num:0≤(1:ℝ)) hBound hz _ hf hLim]
  exact integral_indicator_one isClosed_sphere.measurableSet

/-- True exit profile bounds from almost-everywhere zero inner
boundary and actual outer boundary values. The exceptional locus is
measurable, and its absence from the exit law is derived from the
genuine compact capacity-null theorem. -/
theorem jw_actual_annular_harmonic_sandwich (c:ℂ){r R:ℝ}(hr:0<r)(hR:r<R)
    (G:ℂ→ℝ)(hG:Measurable G)(hH:HarmonicOnNhd G (jwAnnulus c r R))
    {B a b:ℝ}(hB:0≤B)(hBound:∀z∈jwAnnulus c r R,‖G z‖≤B)(hab:a≤b)
    (hOuter:∀y∈sphere c R,a≤G y ∧ G y≤b)
    (hOuterLim:∀y∈sphere c R,Tendsto G (𝓝[jwAnnulus c r R] y) (𝓝 (G y)))
    {E:Set ℂ}(hE:MeasurableSet E)(hED:E⊆sphere c r)
    (hCap:∀A⊆E,IsCompact A→jwLogCapacity A=0)
    (hInnerLim:∀y∈sphere c r,y∉E→Tendsto G (𝓝[jwAnnulus c r R] y) (𝓝 0))
    {z:ℂ}(hz:z∈jwAnnulus c r R):
    a*jwAnnularProfile c r R z≤G z ∧ G z≤b*jwAnnularProfile c r R z:=by
  let D:=jwAnnulus c r R
  let ω:=complexBrownianMeasure D z
  letI:IsProbabilityMeasure ω:=complexBrownianMeasure_probability (jwAnnulus_open c r R)
    (jwAnnulus_bounded c r R) z
  let f:ℂ→ℝ:=(sphere c R).indicator G
  have hf:Measurable f:=hG.indicator isClosed_sphere.measurableSet
  have hEo:E⊆Dᶜ:=by
    intro y hy hY
    have hs:‖y-c‖=r:=by simpa [mem_sphere,dist_eq_norm] using hED hy
    have hd:=(jwAnnulus_mem c y r R).mp hY
    linarith
  have hNull:ω E=0:=jw_complex_harmonic_Borel_capacity_null
    (jwAnnulus_open c r R) (jwAnnulus_bounded c r R) hE hEo hCap hz
  have hGood:∀ᵐy∂ω,y∉E:=by
    apply ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using hNull
  have hBoundary:∀ᵐy∂ω,y∈sphere c r∪sphere c R:=
    (ae_iff.mpr (complexBrownianMeasure_frontier (jwAnnulus_open c r R) hz)).mono
      (fun y hy=>jwAnnulus_frontier_subset c r R hy)
  have hNotR (y:ℂ)(hy:y∈sphere c r):y∉sphere c R:=by
    intro hh
    have he:‖y-c‖=r:=by simpa [mem_sphere,dist_eq_norm] using hy
    have hR':‖y-c‖=R:=by simpa [mem_sphere,dist_eq_norm] using hh
    linarith
  have hLim:∀ᵐy∂ω,Tendsto G (𝓝[D] y) (𝓝 (f y)):=by
    filter_upwards [hBoundary,hGood] with y hy he
    rcases hy with hy|hy
    · rw [show f y=0 from Set.indicator_of_notMem (hNotR y hy) _]
      exact hInnerLim y hy he
    · rw [show f y=G y from Set.indicator_of_mem hy _]
      exact hOuterLim y hy
  have hEq:=actual_complex_harmonic_exit_integral
    (jwAnnulus_open c r R) (jwAnnulus_bounded c r R) hH hB hBound hz f hf hLim
  have hFI:Integrable f ω:=by
    apply Integrable.of_bound hf.aestronglyMeasurable (max |a| |b|)
    filter_upwards [hBoundary] with y hy
    rcases hy with hy|hy
    · rw [show f y=0 from Set.indicator_of_notMem (hNotR y hy) _,norm_zero]
      exact (abs_nonneg _).trans (le_max_left _ _)
    · rw [show f y=G y from Set.indicator_of_mem hy _,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hOuter y hy).1,neg_abs_le a,le_max_left |a| |b|],
        by linarith [(hOuter y hy).2,le_abs_self b,le_max_right |a| |b|]⟩
  let g:ℂ→ℝ:=(sphere c R).indicator (fun _=> (1:ℝ))
  have hgI:Integrable g ω:=(integrable_const (1:ℝ)).indicator isClosed_sphere.measurableSet
  have hLow:∀ᵐy∂ω,a*g y≤f y:=by
    filter_upwards [hBoundary] with y hy
    rcases hy with hy|hy
    · simp [f,g,Set.indicator_of_notMem (hNotR y hy)]
    · simpa [f,g,Set.indicator_of_mem hy] using (hOuter y hy).1
  have hUp:∀ᵐy∂ω,f y≤b*g y:=by
    filter_upwards [hBoundary] with y hy
    rcases hy with hy|hy
    · simp [f,g,Set.indicator_of_notMem (hNotR y hy)]
    · simpa [f,g,Set.indicator_of_mem hy] using (hOuter y hy).2
  have hL:=integral_mono_ae (hgI.const_mul a) hFI hLow
  have hU:=integral_mono_ae hFI (hgI.const_mul b) hUp
  rw [integral_const_mul,←hEq] at hL hU
  have hgEq:(∫y,g y∂ω)=jwAnnularProfile c r R z:=
    (integral_indicator_one isClosed_sphere.measurableSet).trans
      (jwAnnularProfile_actual_exit c hr hR hz).symm
  rw [hgEq] at hL hU
  exact ⟨hL,hU⟩

end Caloric.Actual
