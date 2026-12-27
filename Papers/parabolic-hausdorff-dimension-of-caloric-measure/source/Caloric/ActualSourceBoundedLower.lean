import Caloric.ActualSourceBoundedGauge
import Caloric.ActualSourceOuterFaceReflection

/-! Exact bounded-domain lower-dimension conclusion: the original
row-II selected compact block, literal spatial and time strips, both
clock orientations, genuine total first-hit laws. All face-null
requirements discharged by actual successive-strip conditional survival.
Regularity of the essential boundary is handled by the distinct actual
good-scale/irregular-carrier package. Source-only pending this wrapper. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1200000

theorem sourceAllPoleBlock_fourteen (w:IndependentRenewalClocks)(c:Clock)(z:SpaceTime 1):
    (1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime c (actualPeriodicObstacle (sourceAllPoleBlock w))ᶜ z p≤14}:=by
  let b:=renewalPhysicalOnsets sourceAllPoleB 1 w
  have hK:16≤sourceListK 66:=sourceListK_ge16 (by norm_num)
  have hρ3:contractRho 66≤1/3:=by
    have h:=(sourceListRho_bounds (by norm_num:19≤66)).2.1
    norm_num at h;linarith
  have hSep:∀k i j,i<j→26*anchorRad sourceAllPoleB k≤b k j-b k i:=by
    intro k i j hij
    simpa only [NNReal.coe_one,one_mul,mul_one] using
      renewalPhysicalOnsets_sep sourceAllPoleB_pos (by norm_num:0<(1:ℝ≥0)) w k i j hij
  exact actualSourcePeriodic_fourteen hK sourceAllPoleRho_pos.le hρ3 b hSep c z

theorem actual_source_selected_bounded_measure (n:ℕ):
    ∃ w:IndependentRenewalClocks,
    let Ω:=sourceBoundedDomain (n:=n) (sourceAllPoleBlock w)
    IsOpen Ω∧IsConnected Ω∧(0,timeMake 0)∈Ω∧
    Ω⊆sourceOpenBox (n+1) 1∧timeReflect '' Ω=Ω∧
    ∀c:Clock,∀z∈Ω,
      (∀p:SpatialPath (n+1),exitTime c Ω z p≤2)∧
      ENNReal.ofReal (((n+1:ℕ):ℝ)+1+1/26000)<
        parabolicLowerDim (caloricMeasure (wienerMeasure (n+1)) c Ω z):=by
  obtain ⟨w,σ,hEx,hBall⟩:=actual_source_allpole_selected_block
  let D:=sourceAllPoleBlock w
  have hD:IsCompact D:=sourceAllPoleBlock_compact w
  have hX:=sourceAllPoleBlock_unit w
  have hT:=sourceAllPoleBlock_time w
  refine ⟨w,sourceBoundedDomain_open hD hX hT,sourceBoundedDomain_connected D,
    sourceBoundedDomain_zero D,sourceBoundedDomain_subset_box D,sourceBoundedDomain_timeReflect D,?_⟩
  intro c z hz
  have hFace:=actual_source_all_outer_faces_both hD hX hT (sourceAllPoleBlock_fourteen w .forward) c hz
  exact ⟨sourceBoundedDomain_exit_two hD hX hT c hz,
    actual_source_bounded_lower_dimension w σ hEx hBall c hz hFace⟩

end Caloric.Actual
