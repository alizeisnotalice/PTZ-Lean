import Caloric.ActualJWLogDifferential

/-! Actual §3 disk contribution.  The exact lower bound for the
radial log derivative is m/(S+r), rather than a mere heuristic
point-source approximation.  No Green-function existence, flux or
harmonic-measure identity is folded into this analytic inequality. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real

section Hilbert
variable {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem jwDiscLog_radial_lower (c z a:X){r:ℝ}(hr:0≤r)
    (ha:‖a-c‖≤r)(hS:r<‖z-c‖):
    ‖z-c‖/(‖z-c‖+r)≤jwLogDifferential z a (z-c):=by
  let x:=z-c
  let y:=a-c
  let S:=‖x‖
  let t:=‖y‖
  have hS':r<S:=hS
  have hS0:0<S:=hr.trans_lt hS'
  have ht:0≤t:=norm_nonneg _
  have hrt:t≤r:=ha
  have hd:x-y=z-a:=by dsimp [x,y];abel
  have hne:x-y≠0:=by
    intro hh
    have he:x=y:=sub_eq_zero.mp hh
    have hNorm:S=t:=congrArg norm he
    linarith
  have hPos:0<‖x-y‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hInner: -r*S≤(inner ℝ (x) (y)):=by
    have hB:= (abs_le.mp (abs_real_inner_le_norm x y)).1
    have hMul:=mul_le_mul_of_nonneg_left hrt hS0.le
    change -(S*t)≤(inner ℝ (x) (y)) at hB
    nlinarith
  have hSq:0≤r^2-t^2:=by nlinarith
  have h1:=mul_nonneg (sub_nonneg.mpr hS'.le)
    (show 0≤(inner ℝ (x) (y))+r*S from by linarith)
  have h2:=mul_nonneg hS0.le hSq
  rw [jwLogDifferential_apply,←hd]
  change S/(S+r)≤(inner ℝ (x-y) (x))/‖x-y‖^2
  apply (div_le_div_iff₀ (by positivity) hPos).2
  have hn:‖x-y‖^2=S^2-2*(inner ℝ x y)+t^2:=norm_sub_sq_real x y
  have hi:inner ℝ (x-y) x=S^2-inner ℝ x y:=by
    rw [inner_sub_left x y x,real_inner_self_eq_norm_sq,real_inner_comm y x]
  rw [hn,hi]
  change S*(S^2-2*(inner ℝ (x) (y))+t^2)≤(S^2-(inner ℝ (x) (y)))*(S+r)
  nlinarith [h1,h2]

theorem jwDiscLog_distance_lower (c z a:X){r:ℝ}
    (ha:‖a-c‖≤r):‖z-c‖-r≤‖z-a‖:=by
  have hh:‖z-c‖≤‖z-a‖+‖a-c‖:=calc
    _=‖(z-a)+(a-c)‖:=by rw [sub_add_sub_cancel]
    _≤_:=norm_add_le _ _
  linarith

/-- Genuine finite-measure disk log potential increases radially,
quantitatively, everywhere outside the disk. -/
theorem jwDiscPotential_radial_lower (μ:Measure X)[IsFiniteMeasure μ]
    {K:Set X}(hK:IsCompact K)(c z:X){r:ℝ}(hr:0≤r)
    (hKdisc:∀a∈K,‖a-c‖≤r)(hS:r<‖z-c‖):
    (μ K).toReal*(‖z-c‖/(‖z-c‖+r))≤
      jwExteriorPotentialDerivative μ K z (z-c):=by
  let δ:=‖z-c‖-r
  have hδ:0<δ:=sub_pos.mpr hS
  have hSep:∀a∈K,δ≤‖z-a‖:=fun a ha=>jwDiscLog_distance_lower c z a (hKdisc a ha)
  let C:ℝ:=‖z-c‖/(‖z-c‖+r)
  have hI:=jwLogDifferential_integrableOn μ hK hδ hSep
  have hEval:Integrable (fun a=>jwLogDifferential z a (z-c)) (μ.restrict K):=
    (ContinuousLinearMap.apply ℝ ℝ (z-c)).integrable_comp hI
  unfold jwExteriorPotentialDerivative
  rw [ContinuousLinearMap.integral_apply hI]
  calc
    _=∫ a in K,C∂μ:=by rw [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
    _≤_:=integral_mono_ae (integrable_const _) hEval (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
      exact jwDiscLog_radial_lower c z a hr (hKdisc a ha) hS)

theorem jwDiscPotential_derivative_upper (μ:Measure X)[IsFiniteMeasure μ]
    {K:Set X}(hK:IsCompact K)(c z:X){r:ℝ}
    (hKdisc:∀a∈K,‖a-c‖≤r)(hS:r<‖z-c‖):
    ‖jwExteriorPotentialDerivative μ K z‖≤(μ K).toReal/(‖z-c‖-r):=by
  let δ:=‖z-c‖-r
  have hδ:0<δ:=sub_pos.mpr hS
  have hSep:∀a∈K,δ≤‖z-a‖:=fun a ha=>jwDiscLog_distance_lower c z a (hKdisc a ha)
  have hInt:=jwLogDifferential_integrableOn μ hK hδ hSep
  unfold jwExteriorPotentialDerivative
  calc
    _≤∫ a in K,‖jwLogDifferential z a‖∂μ:=norm_integral_le_integral_norm _
    _≤∫ a in K,(1/δ)∂μ:=integral_mono_ae hInt.norm (integrable_const _) (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
      rw [jwLogDifferential_norm z a (sub_ne_zero.mp (norm_pos_iff.mp (hδ.trans_le (hSep a ha))))]
      exact one_div_le_one_div_of_le hδ (hSep a ha))
    _=_:=by rw [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul] <;> unfold δ <;> ring

end Hilbert
end Caloric.Actual
