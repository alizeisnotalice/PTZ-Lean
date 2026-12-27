import Caloric.ActualSourceFixedLower
import Caloric.ActualLiteralUpper

/-! Literal Theorem 1 for the actual supremum over every open
domain/nonzero law, both genuine clocks. The lower witness has true
finite exit horizon seven, so nonzero measure is proved, not assumed.
Source-only until actual kernel validation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1200000

def sourceFixedTimeReflectHomeomorph (n:ℕ):SpaceTime n≃ₜ SpaceTime n where
  toEquiv:=
    {toFun:=timeReflect,invFun:=timeReflect,left_inv:=timeReflect_involutive,right_inv:=timeReflect_involutive}
  continuous_toFun:=timeReflect_isometry.continuous
  continuous_invFun:=timeReflect_isometry.continuous

theorem actual_fixed_lower_both (n:ℕ)(c:Clock):
    ∃Ω:Set (SpaceTime (n+1)),∃z∈Ω,IsOpen Ω∧IsConnected Ω∧
      (∀ᵐp∂wienerMeasure (n+1),exitTime c Ω z p≤7)∧
      ENNReal.ofReal (((n+1:ℕ):ℝ)+1+(1/4170:ℝ))<
        parabolicUpperDim (caloricMeasure (wienerMeasure (n+1)) c Ω z):=by
  obtain ⟨Ω,z,hz,hΩ,hConn,hFin,hDim⟩:=actual_fixed_lower_forward n
  cases c
  · let R:=sourceFixedTimeReflectHomeomorph (n+1)
    have hR:Isometry R:=timeReflect_isometry
    have hO:IsOpen (timeReflect '' Ω):=R.isOpenMap Ω hΩ
    have hC:IsConnected (timeReflect '' Ω):=hConn.image timeReflect hR.continuous.continuousOn
    refine ⟨timeReflect '' Ω,timeReflect z,mem_image_of_mem _ hz,hO,hC,?_,?_⟩
    · filter_upwards [hFin] with p hp
      change exitTime (oppositeClock .forward) (timeReflect '' Ω) (timeReflect z) p≤7
      rwa [reflection_exitTime]
    · rw [show Clock.backward=oppositeClock .forward from rfl,reflection_caloricMeasure _ _ hΩ z]
      change ENNReal.ofReal (((n+1:ℕ):ℝ)+1+1/4170)<
        upperMeasureDim (Measure.map R (caloricMeasure (wienerMeasure (n+1)) .forward Ω z))
      rw [upperMeasureDim_map_isometric_homeomorph R hR]
      exact hDim
  · exact ⟨Ω,z,hz,hΩ,hConn,hFin,hDim⟩

theorem actual_caloric_dimension_strict_lower (n:ℕ)(hn:0<n)(c:Clock):
    ENNReal.ofReal ((n:ℝ)+1+1/4170)<actualCaloricDimension n c:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨Ω,z,hz,hΩ,hConn,hF,hDim⟩:=actual_fixed_lower_both k c
  let μ:=caloricMeasure (wienerMeasure (k+1)) c Ω z
  have hμ:μ≠0:=by
    have hA:∀ᵐp∂wienerMeasure (k+1),p∈finiteExitSet c Ω z:=by
      filter_upwards [hF] with p hp
      exact ne_top_of_le_ne_top (by norm_num) hp
    have h1:μ univ=1:=by
      rw [caloricMeasure_total _ hΩ z]
      have hA':finiteExitSet c Ω z=ᵐ[wienerMeasure (k+1)] univ:=ae_eq_univ.2 hA
      exact (measure_congr hA').trans measure_univ
    intro h
    rw [h] at h1
    simp at h1
  exact hDim.trans_le (le_sSup ⟨Ω,z,hz,hΩ,hμ,rfl⟩)

theorem actual_literal_theorem_one (n:ℕ)(hn:0<n)(c:Clock):
    ENNReal.ofReal ((n:ℝ)+1+1/4170)<actualCaloricDimension n c∧
    actualCaloricDimension n c≤(n:ℝ≥0∞)+4/3:=
  ⟨actual_caloric_dimension_strict_lower n hn c,actual_caloric_dimension_upper n hn c⟩

end Caloric.Actual
