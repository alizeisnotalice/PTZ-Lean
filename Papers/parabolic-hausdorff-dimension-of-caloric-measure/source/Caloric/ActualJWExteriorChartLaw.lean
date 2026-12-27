import Caloric.ActualJWExteriorChartLimit

/-! Promote the genuine exterior/chart test equality for continuous
tests vanishing at the inversion seam into equality of finite
measures, since both seam singleton masses are zero. Actual
probability (recurrence for compact obstacles containing a disk)
follows, not assumed. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex Real
set_option maxHeartbeats 1500000

private def jwZeroTest (f:ℂ→ᵇℝ)(j:ℕ):ℂ→ᵇℝ:=
  BoundedContinuousFunction.mkOfBound
    ⟨fun w=>f w-f 0*Real.exp (-((j:ℝ)*‖w‖)),
      f.continuous.sub (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_norm).neg))⟩ (4*‖f‖)
    (by
      intro x y
      have hE(w:ℂ):|Real.exp (-((j:ℝ)*‖w‖))|≤1:=by
        rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
      have hB(w:ℂ):|f w-f 0*Real.exp (-((j:ℝ)*‖w‖))|≤2*‖f‖:=by
        calc
          _≤|f w|+|f 0*Real.exp (-((j:ℝ)*‖w‖))|:=abs_sub _ _
          _≤‖f‖+‖f‖*1:=by
            rw [abs_mul]
            exact add_le_add (f.norm_coe_le_norm w)
              (mul_le_mul (f.norm_coe_le_norm 0) (hE w) (abs_nonneg _) (norm_nonneg _))
          _=_:=by ring
      rw [Real.dist_eq]
      change |(f x-f 0*Real.exp (-((j:ℝ)*‖x‖)))-(f y-f 0*Real.exp (-((j:ℝ)*‖y‖)))|≤4*‖f‖
      exact (abs_sub _ _).trans (by
        have hx:=hB x
        have hy:=hB y
        linarith))

private theorem jwZeroTest_zero (f:ℂ→ᵇℝ)(j:ℕ):jwZeroTest f j 0=0:=by
  change f 0-f 0*Real.exp (-((j:ℝ)*‖(0:ℂ)‖))=0
  simp

private theorem jwZeroTest_integral_tendsto (μ:Measure ℂ)[IsFiniteMeasure μ]
    (h0:μ {0}=0)(f:ℂ→ᵇℝ):
    Tendsto (fun j:ℕ=>∫w,jwZeroTest f j w∂μ) atTop (𝓝 (∫w,f w∂μ)):=by
  apply tendsto_integral_of_dominated_convergence (fun _=>2*‖f‖)
  · intro j
    exact (jwZeroTest f j).continuous.measurable.aestronglyMeasurable
  · exact integrable_const _
  · intro j
    apply ae_of_all
    intro w
    change |f w-f 0*Real.exp (-((j:ℝ)*‖w‖))|≤2*‖f‖
    have hE:|Real.exp (-((j:ℝ)*‖w‖))|≤1:=by
      rw [abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
    calc
      _≤|f w|+|f 0*Real.exp (-((j:ℝ)*‖w‖))|:=abs_sub _ _
      _≤‖f‖+‖f‖*1:=by
        rw [abs_mul]
        exact add_le_add (f.norm_coe_le_norm w)
          (mul_le_mul (f.norm_coe_le_norm 0) hE (abs_nonneg _) (norm_nonneg _))
      _=_:=by ring
  · have hAE:∀ᵐw∂μ,w≠0:=ae_iff.mpr (by simpa using h0)
    filter_upwards [hAE] with w hw
    have hN:0<‖w‖:=norm_pos_iff.mpr hw
    have ht:Tendsto (fun j:ℕ=>(j:ℝ)*‖w‖) atTop atTop:=
      (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hN
    have he:=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
    change Tendsto (fun j:ℕ=>f w-f 0*Real.exp (-((j:ℝ)*‖w‖))) atTop (𝓝 (f w))
    simpa only [Function.comp_def,mul_zero,sub_zero] using tendsto_const_nhds.sub (he.const_mul (f 0))

theorem jw_measures_eq_vanishing_zero_tests (μ ν:Measure ℂ)
    [IsFiniteMeasure μ][IsFiniteMeasure ν](hμ:μ {0}=0)(hν:ν {0}=0)
    (hT:∀f:ℂ→ᵇℝ,f 0=0→(∫w,f w∂μ)=∫w,f w∂ν):
    μ=ν:=by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have H:=jwZeroTest_integral_tendsto μ hμ f
  have H':=jwZeroTest_integral_tendsto ν hν f
  have he:∀j:ℕ,(∫w,jwZeroTest f j w∂μ)=∫w,jwZeroTest f j w∂ν:=
    fun j=>hT (jwZeroTest f j) (jwZeroTest_zero f j)
  exact tendsto_nhds_unique (H.congr' (Eventually.of_forall he)) H'

theorem jwComplexExit_exterior_point_zero {K:Set ℂ}(hK:IsCompact K){r:ℝ}(hr:0<r)
    (hInner:ball 0 r⊆K){z:ℂ}(hz:z∉K):
    jwComplexExit Kᶜ z {0}=0:=by
  have hO:IsOpen Kᶜ:=hK.isClosed.isOpen_compl
  have hSub:({0}:Set ℂ)⊆(frontier Kᶜ)ᶜ:=by
    rintro w hw hF
    have he:w=0:=hw
    subst w
    have hN:K∈𝓝 (0:ℂ):=Filter.mem_of_superset (ball_mem_nhds _ hr) hInner
    have hCl:¬(0:ℂ)∈closure Kᶜ:=by
      intro hh
      have H:=mem_closure_iff.1 hh (ball 0 r) isOpen_ball (mem_ball_self hr)
      obtain ⟨w,hwB,hwK⟩:=H
      exact hwK (hInner hwB)
    exact hCl (frontier_subset_closure hF)
  exact measure_mono_null hSub (jwComplexExit_frontier_full hO hz)

theorem jwComplexExit_exterior_inversion_actual {K:Set ℂ}(hK:IsCompact K){r:ℝ}(hr:0<r)
    (hInner:ball 0 r⊆K){z:ℂ}(hz:z∉K):
    Measure.map (Inv.inv:ℂ→ℂ) (jwComplexExit Kᶜ z)=
      jwComplexExit (jwInfinityChart K) z⁻¹:=by
  let D:=jwInfinityChart K
  have hD:=jwInfinityChart_open_compact hK
  have hB:=jwInfinityChart_bounded_of_inner_ball hr hInner
  have hz0:z≠0:=fun he=>hz (he ▸ hInner (mem_ball_self hr))
  have hzD:z⁻¹∈D:=Or.inr (by simpa only [inv_inv] using hz)
  have hμ0:jwComplexExit Kᶜ z {0}=0:=jwComplexExit_exterior_point_zero hK hr hInner hz
  have hμInv0:Measure.map (Inv.inv:ℂ→ℂ) (jwComplexExit Kᶜ z) {0}=0:=by
    rw [Measure.map_apply measurable_inv (measurableSet_singleton (0:ℂ))]
    have hEq:(Inv.inv:ℂ→ℂ) ⁻¹' {0}={0}:=by ext w;simp [inv_eq_zero]
    rwa [hEq]
  have hν0:jwComplexExit D z⁻¹ {0}=0:=
    jwComplexExit_bounded_point_polar hD hB hzD (inv_ne_zero hz0)
  haveI:IsFiniteMeasure (jwComplexExit Kᶜ z):=by unfold jwComplexExit harmonicMeasure;infer_instance
  haveI:IsFiniteMeasure (jwComplexExit D z⁻¹):=by unfold jwComplexExit harmonicMeasure;infer_instance
  exact jw_measures_eq_vanishing_zero_tests _ _ hμInv0 hν0
    (fun f hf0=>jwExterior_inv_test_eq_chart hK hr hInner hz f hf0)

theorem jwComplexExit_exterior_probability {K:Set ℂ}(hK:IsCompact K){r:ℝ}(hr:0<r)
    (hInner:ball 0 r⊆K){z:ℂ}(hz:z∉K):
    IsProbabilityMeasure (jwComplexExit Kᶜ z):=by
  have H:=jwComplexExit_exterior_inversion_actual hK hr hInner hz
  have hProb:IsProbabilityMeasure (Measure.map (Inv.inv:ℂ→ℂ) (jwComplexExit Kᶜ z)):=by
    rw [H]
    exact jwComplexExit_bounded_probability (jwInfinityChart_open_compact hK)
      (jwInfinityChart_bounded_of_inner_ball hr hInner) _
  exact (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mp hProb

end Caloric.Actual
