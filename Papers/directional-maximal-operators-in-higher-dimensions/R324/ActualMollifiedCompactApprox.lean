import R324.ActualPlanarClassAllRadiiJumpL2
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
namespace R324
open MeasureTheory Set Filter Complex Real Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators Convolution ContDiff
noncomputable section
set_option maxHeartbeats 2300000

def compactSmoothSchwartz (g:Plane→ℂ)(hc:ContDiff ℝ ∞ g)(hs:HasCompactSupport g):SchwartzMap Plane ℂ where
  toFun:=g
  smooth':=hc
  decay':=by
    intro k n
    let w:Plane→ℝ:=fun x=>‖x‖^k*‖iteratedFDeriv ℝ n g x‖
    have hW:Continuous w:=(continuous_norm.pow _).mul (hc.continuous_iteratedFDeriv (m:=n) (by exact_mod_cast (le_top:(n:ℕ∞)≤⊤))).norm
    have hC:HasCompactSupport w:=(hs.iteratedFDeriv (𝕜:=ℝ) n).norm.mul_left
    obtain ⟨C,hC⟩:=hC.exists_bound_of_continuous hW
    exact ⟨C,fun x=>by simpa only [w,Real.norm_of_nonneg (by positivity:0≤‖x‖^k*‖iteratedFDeriv ℝ n g x‖)] using hC x⟩

def inputBump (n:ℕ):ContDiffBump (0:Plane) where
  rIn:=(1/((n:ℝ)+1))/2
  rOut:=1/((n:ℝ)+1)
  rIn_pos:=by positivity
  rIn_lt_rOut:=half_lt_self (by positivity)
def inputCutoff (f:Plane→ℂ)(n:ℕ):Plane→ℂ:=
  (Metric.closedBall (0:Plane) ((n:ℝ)+1)).indicator f
def inputMollified (f:Plane→ℂ)(n:ℕ):Plane→ℂ:=
  (inputBump n).normed volume ⋆[lsmul ℝ ℝ,volume] inputCutoff f n

lemma inputCutoff_measurable {f:Plane→ℂ}(hmf:Measurable f)(n:ℕ):Measurable (inputCutoff f n):=
  hmf.indicator Metric.isClosed_closedBall.measurableSet
lemma inputCutoff_bound {f:Plane→ℂ}{M:ℝ}(hM:∀x,‖f x‖≤M)(n:ℕ)(x:Plane):
    ‖inputCutoff f n x‖≤M:=by
  unfold inputCutoff
  by_cases hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1)
  · simpa [hx] using hM x
  · simpa [hx] using (norm_nonneg (f x)).trans (hM x)
lemma inputCutoff_compact (f:Plane→ℂ)(n:ℕ):HasCompactSupport (inputCutoff f n):=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (Set.support_indicator_subset)
lemma inputCutoff_integrable {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(n:ℕ):
    Integrable (inputCutoff f n):=by
  rw [inputCutoff,integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact (integrableOn_const (C:=M) (isCompact_closedBall (0:Plane) ((n:ℝ)+1)).measure_lt_top.ne).mono'
    hmf.aestronglyMeasurable.restrict (Eventually.of_forall hM)
lemma inputMollified_smooth {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(n:ℕ):
    ContDiff ℝ ∞ (inputMollified f n):=
  (inputBump n).hasCompactSupport_normed.contDiff_convolution_left _ (inputBump n).contDiff_normed
    (inputCutoff_integrable hmf hM n).locallyIntegrable
lemma inputMollified_compact (f:Plane→ℂ)(n:ℕ):HasCompactSupport (inputMollified f n):=
  (inputBump n).hasCompactSupport_normed.convolution _ (inputCutoff_compact f n)

def inputMollifiedSchwartz {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(n:ℕ):SchwartzMap Plane ℂ:=
  compactSmoothSchwartz (inputMollified f n) (inputMollified_smooth hmf hM n) (inputMollified_compact f n)
lemma inputMollifiedSchwartz_eq {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(n:ℕ)(x:Plane):
    inputMollifiedSchwartz hmf hM n x=inputMollified f n x:=rfl

def inputBumpMeasure (n:ℕ):Measure Plane:=
  volume.withDensity (fun x=>ENNReal.ofReal ((inputBump n).normed volume x))
instance inputBumpMeasure_probability (n:ℕ):IsProbabilityMeasure (inputBumpMeasure n):=by
  constructor
  unfold inputBumpMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal ((inputBump n).integrable_normed (μ:=volume))
      (Eventually.of_forall ((inputBump n).nonneg_normed (μ:=volume))),(inputBump n).integral_normed (μ:=volume),ENNReal.ofReal_one]

lemma inputMollified_eq_prob (f:Plane→ℂ)(n:ℕ)(x:Plane):
    inputMollified f n x=∫z,inputCutoff f n (x-z) ∂inputBumpMeasure n:=by
  unfold inputMollified inputBumpMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((inputBump n).continuous_normed.measurable.ennreal_ofReal) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal ((inputBump n).nonneg_normed (μ:=volume) _)]
  rfl
lemma inputMollified_bound {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(n:ℕ)(x:Plane):
    ‖inputMollified f n x‖≤M:=by
  rw [inputMollified_eq_prob]
  have hm:Measurable (fun z=>inputCutoff f n (x-z)):=
    (inputCutoff_measurable hmf n).comp (measurable_const.sub measurable_id)
  have hi:Integrable (fun z=>inputCutoff f n (x-z)) (inputBumpMeasure n):=(integrable_const M).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z=>inputCutoff_bound hM n (x-z))
  exact (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm (integrable_const M) (fun z=>inputCutoff_bound hM n (x-z))).trans_eq (by simp))

/-- Genuine a.e. convergence of uniformly bounded smooth compact
mollifications of arbitrary bounded measurable input; cutoff does not
affect any fixed shrinking mollification neighborhood eventually. -/
theorem actual_inputMollified_ae_tendsto {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M):
    ∀ᵐx:Plane∂volume,Tendsto (fun n=>inputMollified f n x) atTop (𝓝 (f x)):=by
  have hLoc:LocallyIntegrable f volume:=by
    rw [locallyIntegrable_iff]
    intro S hS
    exact (integrableOn_const (C:=M) hS.measure_lt_top.ne).mono' hmf.aestronglyMeasurable.restrict (Eventually.of_forall hM)
  have hr:Tendsto (fun n=>(inputBump n).rOut) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hr2:∀ᶠn in (atTop:Filter ℕ),(inputBump n).rOut≤2*(inputBump n).rIn:=by
    exact Eventually.of_forall (fun n=>by unfold inputBump;dsimp;ring_nf;exact le_rfl)
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ:=volume) hr hr2 hLoc] with x hx
  apply hx.congr'
  have hN:∀ᶠn:ℕ in atTop,‖x‖≤(n:ℝ):=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop ‖x‖)
  filter_upwards [hN] with n hn
  unfold inputMollified
  change (∫z,(inputBump n).normed volume z • f (x-z))=
    ∫z,(inputBump n).normed volume z • inputCutoff f n (x-z)
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  by_cases hz:z∈Metric.ball (0:Plane) (inputBump n).rOut
  · have hz':‖z‖<1:=by
      have hh:‖z‖<(inputBump n).rOut:=by simpa only [Metric.mem_ball,dist_zero_right] using hz
      exact hh.trans_le (by unfold inputBump;exact (div_le_one₀ (by positivity)).2 (by linarith [(show 0≤(n:ℝ) by positivity)]))
    have hq:x-z∈Metric.closedBall (0:Plane) ((n:ℝ)+1):=by
      simp only [Metric.mem_closedBall,dist_zero_right]
      exact (norm_sub_le x z).trans (add_le_add hn hz'.le)
    simp [inputCutoff,hq]
  · have he:(inputBump n).normed volume z=0:=by
      apply Function.notMem_support.mp
      rw [(inputBump n).support_normed_eq]
      exact hz
    simp [he]
end
end R324
