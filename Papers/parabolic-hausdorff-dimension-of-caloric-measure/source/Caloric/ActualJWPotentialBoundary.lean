import Caloric.ActualJWEquilibriumPotential
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Actual equilibrium support bound and quantitative nearest-support
estimate. The normalized kernel includes the true infinite diagonal.
Finite energy implies atomlessness. No continuity of equilibrium
potential, or logarithmic domination principle, is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

theorem jwLogKernel_section_lowerSemicontinuous (y:X):
    LowerSemicontinuous (fun x:X=>jwLogKernel x y):=by
  have hE:(fun x:X=>jwLogKernel x y)=
      (fun x:X=>⨆m:ℕ,(jwLogTruncated m (x,y):ℝ≥0∞)):=by
    funext x
    exact jwLogKernel_eq_iSup_truncated (x,y)
  rw [hE]
  apply lowerSemicontinuous_iSup
  intro m
  exact (ENNReal.continuous_coe.comp ((jwLogTruncated_continuous (X:=X) m).comp
    (continuous_id.prodMk continuous_const))).lowerSemicontinuous

theorem jwLogPotential_lowerSemicontinuous (μ:Measure X):
    LowerSemicontinuous (jwLogPotential μ):=by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro x
  unfold jwLogPotential
  calc
    _≤∫⁻ y,liminf (fun z:X=>jwLogKernel z y) (𝓝 x)∂μ:=
      lintegral_mono fun y=>(jwLogKernel_section_lowerSemicontinuous y).le_liminf x
    _≤_:=lintegral_liminf_le (fun z=>
      jwLogKernel_joint_measurable.comp (measurable_const.prodMk measurable_id))

/-- The a.e. equilibrium equality extends to a pointwise upper cap
on the actual support, by lower semicontinuity. -/
theorem jw_potential_support_cap (μ:Measure X){c:ℝ≥0∞}
    (hCap:∀ᵐ x∂μ,jwLogPotential μ x≤c):
    ∀x∈μ.support,jwLogPotential μ x≤c:=by
  intro x hx
  by_contra! hlt
  let A:= {z:X|c<jwLogPotential μ z}
  have hA:IsOpen A:=(jwLogPotential_lowerSemicontinuous μ).isOpen_preimage c
  have hAn:μ A=0:=by
    simpa only [ae_iff,not_le] using hCap
  have hPos:0<μ A:=(Measure.mem_support_iff_forall x).mp hx A (hA.mem_nhds hlt)
  exact hPos.ne' hAn

theorem jw_potential_of_atom_eq_top (μ:Measure X)(x:X)(hx:0<μ {x}):
    jwLogPotential μ x=∞:=by
  apply top_unique
  calc
    ∞=(∞:ℝ≥0∞)*μ {x}:=(ENNReal.top_mul (ne_of_gt hx)).symm
    _=∫⁻y,({x}:Set X).indicator (fun _=>∞) y∂μ:=by
      rw [lintegral_indicator_const (measurableSet_singleton x)]
    _≤jwLogPotential μ x:=by
      apply lintegral_mono
      intro y
      by_cases hy:y=x
      · subst y;simp [jwLogKernel]
      · simp [hy]

theorem jw_potential_finite_ae_atomless (μ:Measure X)
    (hFin:∀ᵐ x∂μ,jwLogPotential μ x≠∞):NullSingletonClass μ:=by
  constructor
  intro x
  by_contra hx
  have hTop:=jw_potential_of_atom_eq_top μ x (pos_iff_ne_zero.mpr hx)
  have hNull:μ {z|jwLogPotential μ z=∞}=0:=by
    simpa only [ae_iff,not_not] using hFin
  exact hx (measure_mono_null (singleton_subset_iff.mpr hTop) hNull)

theorem jw_equilibrium_support_cap_and_atomless {K:Set X} (μ:Measure X)
    [IsProbabilityMeasure μ](hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞):
    (∀x∈μ.support,jwLogPotential μ x≤jwLogEnergy μ)∧NullSingletonClass μ:=by
  have hEq:=jw_equilibrium_potential_eq_ae μ hμ hMin hFin
  exact ⟨jw_potential_support_cap μ (hEq.mono fun _ hx=>le_of_eq hx),
    jw_potential_finite_ae_atomless μ (hEq.mono fun _ hx=>by simpa only [hx] using hFin)⟩

/-- Changing evaluation location with distance ratio ≤ exp L costs
at most L in the actual extended positive log kernel. -/
theorem jw_log_kernel_ratio_le {x y a:X}{L:ℝ}(hL:0≤L)
    (hDist:dist y a≤Real.exp L*dist x a):
    jwLogKernel x a≤jwLogKernel y a+ENNReal.ofReal L:=by
  by_cases hay:y=a
  · simp [hay,jwLogKernel]
  have hy:0<dist y a:=dist_pos.mpr hay
  have hxa:x≠a:=by
    intro he;rw [he,dist_self,mul_zero] at hDist;exact hy.not_ge hDist
  have hx:0<dist x a:=dist_pos.mpr hxa
  have hlog:=Real.log_le_log hy hDist
  rw [Real.log_mul (Real.exp_ne_zero _) hx.ne',Real.log_exp] at hlog
  unfold jwLogKernel
  rw [if_neg hxa,if_neg hay,←ENNReal.ofReal_add (le_max_left 0 _) hL]
  apply ENNReal.ofReal_le_ofReal
  apply max_le
  · positivity
  · linarith [le_max_right 0 (-Real.log (dist y a))]

/-- Any genuine nearest-support point controls the potential with only
a log 2 loss. -/
theorem jw_potential_nearest_cap (μ:Measure X)[IsProbabilityMeasure μ]
    {x y:X}(hNear:∀a∈μ.support,dist x y≤dist x a):
    jwLogPotential μ x≤jwLogPotential μ y+ENNReal.ofReal (Real.log 2):=by
  let k:=fun a:X=>jwLogKernel y a
  have hk:Measurable k:=jwLogKernel_joint_measurable.comp
    (measurable_const.prodMk measurable_id)
  unfold jwLogPotential
  calc
    _≤∫⁻a,k a+ENNReal.ofReal (Real.log 2) ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [Measure.support_mem_ae (μ:=μ)] with a ha
      apply jw_log_kernel_ratio_le (Real.log_nonneg (by norm_num))
      rw [Real.exp_log (by norm_num : 0<(2:ℝ))]
      linarith [dist_triangle y x a, hNear a ha,dist_comm y x]
    _=_:=by
      rw [lintegral_add_left hk,lintegral_const,measure_univ,mul_one]

/-- A local improvement over the log 2 comparison: near support points
the loss is confined to a small ball, and all distant mass costs at most
s, provided the actual evaluation point is within s ρ / 2 of the nearest
point and within ρ/2 of the basepoint. -/
theorem jw_potential_nearest_local_cap (μ:Measure X)[IsProbabilityMeasure μ]
    {x y x₀:X}{ρ s:ℝ}(hρ:0<ρ)(hs:0≤s)(hx:dist x x₀≤ρ/2)
    (hy:dist x y≤s*ρ/2)(hNear:∀a∈μ.support,dist x y≤dist x a):
    jwLogPotential μ x≤jwLogPotential μ y+
      (ENNReal.ofReal (Real.log 2)*μ (ball x₀ ρ)+ENNReal.ofReal s):=by
  let A:=ball x₀ ρ
  let k:=fun a:X=>jwLogKernel y a
  have hk:Measurable k:=jwLogKernel_joint_measurable.comp
    (measurable_const.prodMk measurable_id)
  let loss:=A.indicator (fun _=>ENNReal.ofReal (Real.log 2))
  have hLoss:Measurable loss:=measurable_const.indicator measurableSet_ball
  unfold jwLogPotential
  calc
    _≤∫⁻a,k a+(loss a+ENNReal.ofReal s) ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [Measure.support_mem_ae (μ:=μ)] with a ha
      by_cases hA:a∈A
      · have h : jwLogKernel x a≤jwLogKernel y a+ENNReal.ofReal (Real.log 2) :=
          jw_log_kernel_ratio_le (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (by
            rw [Real.exp_log (by norm_num : 0<(2:ℝ))]
            linarith [dist_triangle y x a,hNear a ha,dist_comm y x])
        have h' : jwLogKernel y a+ENNReal.ofReal (Real.log 2)≤
            jwLogKernel y a+(ENNReal.ofReal (Real.log 2)+ENNReal.ofReal s):=
          by gcongr; exact le_self_add
        simpa only [k,loss,indicator_of_mem hA] using h.trans h'
      · have hd:ρ/2≤dist x a:=by
          have hA':ρ≤dist x₀ a:=by
            have h':¬dist a x₀<ρ:=fun h=>hA (mem_ball.mpr h)
            simpa only [dist_comm x₀ a] using le_of_not_gt h'
          linarith [dist_triangle x₀ x a,dist_comm x₀ x]
        have hR:dist y a≤Real.exp s * dist x a:=by
          have hMul:dist x y≤s*dist x a:=hy.trans (by
            have h:=mul_le_mul_of_nonneg_left hd hs
            linarith)
          have hExp:1+s≤Real.exp s:=by linarith [Real.add_one_le_exp s]
          have hProd:=mul_le_mul_of_nonneg_right hExp (dist_nonneg (x:=x) (y:=a))
          rw [add_mul,one_mul] at hProd
          linarith [dist_triangle y x a,dist_comm y x]
        simpa only [k,loss,indicator_of_notMem hA,zero_add] using
          jw_log_kernel_ratio_le hs hR
    _=_:=by
      rw [lintegral_add_left hk,lintegral_add_left hLoss]
      unfold loss A k
      rw [lintegral_indicator_const measurableSet_ball,lintegral_const,measure_univ,mul_one]

end Caloric.Actual
