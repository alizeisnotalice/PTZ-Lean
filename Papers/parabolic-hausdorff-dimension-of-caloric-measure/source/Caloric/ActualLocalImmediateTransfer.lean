import Caloric.ActualImmediateReturn
import Caloric.ActualCoordinateLiftHit
import Caloric.ActualExitSupport

/-! Actual local immediate-return transfer and free-coordinate lift.
Only the active coordinate determines the return, and a neighborhood
of the original initial point is retained until its (random) first
departure; no uniform deterministic dwell time is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1200000

theorem actual_immediate_coordinate_lift {n:ℕ}(i:Fin (n+1))(c:Clock)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty)(z:SpaceTime (n+1)):
    wienerMeasure (n+1) (actualImmediateReturn c (actualCoordinateProject i ⁻¹' Ω) z)=
      wienerMeasure 1 (actualImmediateReturn c Ω (actualCoordinateProject i z)):=by
  let A:=actualImmediateReturn c Ω (actualCoordinateProject i z)
  have hA:MeasurableSet A:=actualImmediateReturn_measurable hΩ hC _
  have he:actualImmediateReturn c (actualCoordinateProject i ⁻¹' Ω) z=
      actualSplitPath i ⁻¹' (A×ˢ(univ:Set (SpatialPath n))):=by
    ext p
    simp only [actualImmediateReturn,actualPositiveHit,hitTimes,mem_setOf_eq,mem_preimage,mem_prod,mem_univ,and_true,A]
    simp_rw [actualCoordinateProject_trajectory]
  rw [he,←Measure.map_apply (actualSplitPath_measurable i) (hA.prod MeasurableSet.univ),
    actualSplitPath_wiener_map,Measure.prod_prod,measure_univ,mul_one]

theorem actual_immediate_local_transfer {n:ℕ}(c:Clock)
    {Ω U V:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hU:IsOpen U)(hV:IsOpen V)
    (hUC:Uᶜ.Nonempty)(hΩC:Ωᶜ.Nonempty)
    (z:SpaceTime n)(hz:z∈V)(hSub:Ω∩V⊆U)
    (hReg:wienerMeasure n (actualImmediateReturn c U z)=1):
    wienerMeasure n (actualImmediateReturn c Ω z)=1:=by
  let P:=wienerMeasure n
  have hAE:∀ᵐ p∂P,p∈actualImmediateReturn c U z:=by
    have hM:=actualImmediateReturn_measurable (c:=c) hU hUC z
    rw [ae_iff]
    change P (actualImmediateReturn c U z)ᶜ=0
    rw [measure_compl hM (measure_ne_top _ _),measure_univ,hReg,tsub_self]
  have hOut:∀ᵐ p∂P,p∈actualImmediateReturn c Ω z:=by
    filter_upwards [hAE,wiener_zero_ae (wienerLaw_actual n)] with p hp hp0
    have hτ:0<exitTime c V z p:=exitTime_pos_of_start_inside (c:=c) hV hz hp0
    intro ε hε
    by_cases hFin:exitTime c V z p=⊤
    · obtain ⟨t,ht,htε,hHit⟩:=hp ε hε
      exact ⟨t,ht,htε,fun hIn=>hHit (hSub ⟨hIn,trajectory_before_exit_mem hV (by rw [hFin];exact ENNReal.coe_lt_top)⟩)⟩
    · let τ:ℝ≥0:=(exitTime c V z p).toNNReal
      have hτP:0<τ:=ENNReal.toNNReal_pos hτ.ne' hFin
      let b:=min ε (τ/2)
      have hb:0<b:=lt_min hε (half_pos hτP)
      obtain ⟨t,ht,htb,hHit⟩:=hp b hb
      have htτ:(t:ℝ≥0∞)<exitTime c V z p:=by
        rw [←ENNReal.coe_toNNReal hFin]
        exact ENNReal.coe_lt_coe.mpr (htb.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hτP)))
      exact ⟨t,ht,htb.trans (min_le_left _ _),fun hIn=>hHit (hSub ⟨hIn,trajectory_before_exit_mem hV htτ⟩)⟩
  exact (measure_congr (ae_eq_univ.2 hOut)).trans measure_univ

end Caloric.Actual
