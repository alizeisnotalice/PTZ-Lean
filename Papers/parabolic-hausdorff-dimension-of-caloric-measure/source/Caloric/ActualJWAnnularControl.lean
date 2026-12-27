import Caloric.ActualJWDiscRadial
import Mathlib.MeasureTheory.Measure.Real

/-! Genuine annular integral and exterior gradient estimate, JW
pp.141–142 (also Cufí–Tolsa–Verdera §4). Every nonlocal annulus costs
at most a fixed multiple of the linear mass-growth constant. There
is no use of a pointwise density representative of the measure. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real

theorem jw_dyadic_radius_bracket {r t:ℝ}(hr:0<r)(ht:r≤t)
    (N:ℕ)(hN:t<(2:ℝ)^N*r):
    ∃j<N,(2:ℝ)^j*r≤t ∧ t<(2:ℝ)^(j+1)*r:=by
  induction N with
  | zero=>simp at hN;linarith
  | succ N ih=>
    by_cases hh:t<(2:ℝ)^N*r
    · obtain ⟨j,hj,hL,hU⟩:=ih hh
      exact ⟨j,Nat.lt_succ_of_lt hj,hL,hU⟩
    · exact ⟨N,Nat.lt_succ_self _,le_of_not_gt hh,hN⟩

section Metric
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def jwShellCover (c:X)(r:ℝ)(j:ℕ)(a:X):ℝ :=
  (ball c ((2:ℝ)^(j+1)*r)).indicator (fun _=>1/((2:ℝ)^j*r)) a

theorem jwShellCover_nonneg (c:X){r:ℝ}(hr:0<r)(j:ℕ)(a:X):
    0≤jwShellCover c r j a:=by
  by_cases ha:a∈ball c ((2:ℝ)^(j+1)*r)
  · rw [jwShellCover,indicator_of_mem ha]
    positivity
  · rw [jwShellCover,indicator_of_notMem ha]

theorem jwShellCover_integrable (μ:Measure X)[IsFiniteMeasure μ]
    (c:X)(r:ℝ)(j:ℕ):Integrable (jwShellCover c r j) μ:=by
  exact (integrable_const (1/((2:ℝ)^j*r))).integrableOn.integrable_indicator measurableSet_ball

theorem jw_reciprocal_by_shells (c a:X){r:ℝ}(hr:0<r)
    (N:ℕ)(hL:r≤dist a c)(hU:dist a c<(2:ℝ)^N*r):
    1/dist a c≤∑j∈Finset.range N,jwShellCover c r j a:=by
  obtain ⟨j,hj,hLow,hHigh⟩:=jw_dyadic_radius_bracket hr hL N hU
  calc
    _≤1/((2:ℝ)^j*r):=one_div_le_one_div_of_le (by positivity) hLow
    _=jwShellCover c r j a:=by
      rw [jwShellCover,indicator_of_mem (mem_ball.mpr hHigh)]
    _≤_:=Finset.single_le_sum (fun i _=>jwShellCover_nonneg c hr i a) (Finset.mem_range.mpr hj)

/-- Actual log-scale reciprocal integral from a linear ball budget,
using the entire finite dyadic cover.  If N=0 the support conditions
force the measure to be zero, so no hidden positive-mass premise. -/
theorem jw_reciprocal_shell_bound (μ:Measure X)[IsFiniteMeasure μ]
    (c:X){r M:ℝ}(hr:0<r)(hM:0≤M)(N:ℕ)
    (hSupport:∀ᵐa∂μ,r≤dist a c ∧ dist a c<(2:ℝ)^N*r)
    (hGrowth:∀j<N,μ.real (ball c ((2:ℝ)^(j+1)*r))≤M*((2:ℝ)^(j+1)*r)):
    (∫ a,1/dist a c∂μ)≤2*M*N:=by
  have hI:Integrable (fun a:X=>1/dist a c) μ:=by
    have hm:Measurable (fun a:X=>1/dist a c):=measurable_const.div
      ((continuous_id.dist continuous_const).measurable)
    apply Integrable.of_bound hm.aestronglyMeasurable (1/r)
    filter_upwards [hSupport] with a ha
    rw [Real.norm_of_nonneg (by positivity : 0≤1/dist a c)]
    exact one_div_le_one_div_of_le hr ha.1
  have hSum:Integrable (fun a=>∑j∈Finset.range N,jwShellCover c r j a) μ:=
    integrable_finsetSum _ (fun j _=>jwShellCover_integrable μ c r j)
  calc
    _≤∫ a,∑j∈Finset.range N,jwShellCover c r j a∂μ:=
      integral_mono_ae hI hSum (hSupport.mono fun a ha=>jw_reciprocal_by_shells c a hr N ha.1 ha.2)
    _=∑j∈Finset.range N,∫ a,jwShellCover c r j a∂μ:=
      integral_finsetSum _ (fun j _=>jwShellCover_integrable μ c r j)
    _≤∑_j∈Finset.range N,2*M:=by
      apply Finset.sum_le_sum
      intro j hj
      unfold jwShellCover
      rw [integral_indicator_const _ measurableSet_ball,smul_eq_mul]
      have hd:0<(2:ℝ)^j*r:=by positivity
      have hB:=mul_le_mul_of_nonneg_right (hGrowth j (Finset.mem_range.mp hj))
        (show 0≤1/((2:ℝ)^j*r) from by positivity)
      refine hB.trans_eq ?_
      rw [pow_succ]
      field_simp [hr.ne'] <;> ring
    _=2*M*N:=by simp [mul_comm]

end Metric

section Hilbert
variable {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- The exact gradient receiver for the exterior contribution v:
the field point z stays within r/2 of c, while all far sources lie
outside radius r.  The growth hypothesis is on the actual restricted
measure, so it follows in particular from the whole harmonic measure
bound under the same scales. -/
theorem jwExteriorFar_derivative_bound (μ:Measure X)[IsFiniteMeasure μ]
    {K:Set X}(hK:IsCompact K)(c z:X){r M:ℝ}(hr:0<r)(hM:0≤M)
    (N:ℕ)(hNear:‖z-c‖≤r/2)
    (hFar:∀a∈K,r≤dist a c ∧ dist a c<(2:ℝ)^N*r)
    (hGrowth:∀j<N,(μ.restrict K).real (ball c ((2:ℝ)^(j+1)*r))≤M*((2:ℝ)^(j+1)*r)):
    ‖jwExteriorPotentialDerivative μ K z‖≤4*M*N:=by
  have hSep (a:X)(ha:a∈K):r/2≤‖z-a‖:=by
    have h1:‖a-c‖≤‖a-z‖+‖z-c‖:=by
      rw [←sub_add_sub_cancel a z c]
      exact norm_add_le _ _
    have h2:= (hFar a ha).1
    rw [dist_eq_norm] at h2
    rw [norm_sub_rev a z] at h1
    linarith
  let ν:=μ.restrict K
  have hS:∀ᵐa∂ν,r≤dist a c ∧ dist a c<(2:ℝ)^N*r:=by
    filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    exact hFar a ha
  have hNormInv (w:X):Measurable (fun a:X=>1/‖w-a‖):=by
    exact measurable_const.div (measurable_const.sub measurable_id).norm
  have hi:Integrable (fun a=>1/‖z-a‖) ν:=by
    apply Integrable.of_bound (hNormInv z).aestronglyMeasurable (1/(r/2))
    filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    rw [Real.norm_of_nonneg (by positivity : 0≤1/‖z-a‖)]
    exact one_div_le_one_div_of_le (half_pos hr) (hSep a ha)
  have hj:Integrable (fun a=>1/dist a c) ν:=by
    have hm:Measurable (fun a:X=>1/dist a c):=measurable_const.div
      ((continuous_id.dist continuous_const).measurable)
    apply Integrable.of_bound hm.aestronglyMeasurable (1/r)
    filter_upwards [hS] with a ha
    rw [Real.norm_of_nonneg (by positivity : 0≤1/dist a c)]
    exact one_div_le_one_div_of_le hr ha.1
  have hB:∀ᵐ a∂ν,1/‖z-a‖≤2*(1/dist a c):=by
    filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    have hT:dist a c≤2*‖z-a‖:=by
      have ht:‖a-c‖≤‖a-z‖+‖z-c‖:=by
        rw [←sub_add_sub_cancel a z c]
        exact norm_add_le _ _
      rw [norm_sub_rev a z] at ht
      rw [dist_eq_norm]
      have hFar':r≤‖a-c‖:=by simpa only [dist_eq_norm] using (hFar a ha).1
      linarith [hSep a ha]
    have hD:0<dist a c:=hr.trans_le (hFar a ha).1
    have hE:0<‖z-a‖:=(half_pos hr).trans_le (hSep a ha)
    rw [show 2*(1/dist a c)=2/dist a c by ring]
    exact (div_le_div_iff₀ hE hD).2 (by simpa using hT)
  calc
    _≤∫ a,1/‖z-a‖∂ν:=jwExteriorPotentialDerivative_norm_le μ hK (half_pos hr) hSep
    _≤∫ a,2*(1/dist a c)∂ν:=integral_mono_ae hi (hj.const_mul 2) hB
    _=2*∫ a,1/dist a c∂ν:=integral_const_mul _ _
    _≤2*(2*M*N):=mul_le_mul_of_nonneg_left (jw_reciprocal_shell_bound ν c hr hM N hS hGrowth) (by norm_num)
    _=_:=by ring

end Hilbert
end Caloric.Actual
