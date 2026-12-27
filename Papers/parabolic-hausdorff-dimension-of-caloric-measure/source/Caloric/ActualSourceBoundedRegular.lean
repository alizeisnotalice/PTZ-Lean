import Caloric.ActualSourceBoundedLower
import Caloric.ActualSourceEssentialRegularity

/-! Complete actual first-exit bounded-domain package. The explicit
gauge and stochastic boundary regularity are unconditional. This
does not assert the distinct analytic Perron identification merely
from a stochastic definition: exact source essential boundary is
used for actual continuous-data exit limits. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem actual_source_theorem_two_exit_form (n:ℕ):
    ∃Ω:Set (SpaceTime (n+1)),∃E:Set (SpaceTime (n+1)),
      IsOpen Ω∧IsConnected Ω∧(0,timeMake 0)∈Ω∧
      Ω⊆sourceOpenBox (n+1) 1∧timeReflect '' Ω=Ω∧
      MeasurableSet E∧dimH E≤ENNReal.ofReal ((n:ℝ)+1/33)∧
      (∀c:Clock,∀z∈Ω,
        (∀p:SpatialPath (n+1),exitTime c Ω z p≤2)∧
        ENNReal.ofReal (((n+1:ℕ):ℝ)+1+1/26000)<
          parabolicLowerDim (caloricMeasure (wienerMeasure (n+1)) c Ω z)∧
        caloricMeasure (wienerMeasure (n+1)) c Ω z E=0)∧
      (∀c:Clock,actualStochasticIrregular Ω c⊆E)∧
      (∀q:bgEssentialBoundary Ω,q.val∉E→
        ∀zj:ℕ→SpaceTime (n+1),(∀j,zj j∈Ω)→Tendsto zj atTop (𝓝 q.val)→
        ∀ φ : BoundedContinuousFunction (bgEssentialBoundary Ω) ℝ,
          Tendsto (fun j=>∫y,φ y∂actualEssentialExitMeasure Ω (zj j)) atTop (𝓝 (φ q))):=by
  obtain ⟨w,hO,hConn,hZero,hBox,hRef,hAll⟩:=actual_source_selected_bounded_measure n
  let u:=renewalPhysicalOnsets sourceAllPoleB 1 w
  let Ω:=sourceBoundedDomain (n:=n) (sourceLiteralBlock 66 u)
  have hSep:∀i j k,j<k→26*anchorRad (2*sourceListK 66) i≤u i k-u i j:=by
    intro i j k hjk
    simpa only [sourceAllPoleB,u,NNReal.coe_one,one_mul,mul_one] using
      renewalPhysicalOnsets_sep sourceAllPoleB_pos (by norm_num:0<(1:ℝ≥0)) w i j k hjk
  let E:=sourceInteriorExceptional 66 n u
  have hMeas:MeasurableSet E:=actual_sourceInteriorExceptional_measurable (by norm_num) u n
  have hDim:dimH E≤ENNReal.ofReal ((n:ℝ)+1/33):=by
    have h:=actual_source_interior_exceptional_dim (M:=66) (by norm_num) u hSep n
    norm_num at h ⊢
    exact h
  refine ⟨Ω,E,hO,hConn,hZero,hBox,hRef,hMeas,hDim,?_,?_,?_⟩
  · intro c z hz
    obtain ⟨hTime,hLower⟩:=hAll c z hz
    exact ⟨hTime,hLower,actual_source_exceptional_caloric_null (by norm_num) u hSep n c hz⟩
  · exact fun c=>actual_source_stochastic_irregular_sub (by norm_num) u hSep n c
  · intro q hq zj hj hConv φ
    exact actual_source_essential_test_limit (by norm_num) u hSep n q hq zj hj hConv φ

end Caloric.Actual
