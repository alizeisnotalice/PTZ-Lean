import Caloric.ActualNestedCutCharge

/-! True source temporal strip absorption for a forward path
entering its lower time edge. The original scale is W/16;
the full fourteen-unit trial fits strictly inside the strip.
No random spatial restriction or conditional independence. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1200000

theorem actual_source_time_strip_charge {n:ℕ}
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hBase:∀z:SpaceTime 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward (actualPeriodicObstacle D)ᶜ z p≤14})
    {Ω:Set (SpaceTime (n+1))}(hΩ:IsOpen Ω)
    (z:SpaceTime (n+1))(W:ℝ≥0)(hW:0<W)(hW1:W≤1)
    (hActive:Ω∩{y|timeValue y.2∈Icc (timeValue z.2) (timeValue z.2+(W:ℝ))}⊆
      (actualSourceScaledPeriodic (0:Fin (n+1)) ((W/16)^2) 0 D)ᶜ):
    actualPhysicalHitKernel
      (actualOpenCut_open hΩ (continuous_timeValue.comp continuous_snd) (timeValue z.2+W)) z Ω≤
      1-(1/8192:ℝ≥0∞):=by
  let d:ℝ≥0:=(W/16)^2
  let T:ℝ≥0:=14*d
  have hd:0<d:=by unfold d;positivity
  have hTw:T<W:=by
    have hW':(W:ℝ)≤1:=by exact_mod_cast hW1
    have hWp:0<(W:ℝ):=by exact_mod_cast hW
    have hR:(14:ℝ)*((W:ℝ)/16)^2<(W:ℝ):=by nlinarith [mul_nonneg (sub_nonneg.mpr hW') hWp.le]
    exact_mod_cast hR
  let C:=actualSourceScaledPeriodic (0:Fin (n+1)) d 0 D
  have hC:IsClosed C:=actualSourceScaledPeriodic_closed _ _ _ hD hX hT
  let A:Set (SpatialPath (n+1)):={p|exitTime .forward Cᶜ z p≤(T:ℝ≥0∞)}
  have hA:MeasurableSet A:=measurableSet_le (exitTime_measurable hC.isOpen_compl z) measurable_const
  have hQ:=(actualSourceScaledPeriodic_fourteen (0:Fin (n+1)) hd 0 hD hX hT hBase .forward z)
  have hMass:(1/8192:ℝ≥0∞)≤wienerMeasure (n+1) A:=by simpa [A,C,T,mul_comm] using hQ
  apply actual_cut_survival_of_good_event hΩ (continuous_timeValue.comp continuous_snd) _ z hA hMass
  intro p hp
  obtain ⟨u,hu,hHit⟩:=(exitTime_le_iff_hit hC.isOpen_compl z p T).mp hp
  have huR:(u:ℝ)<(W:ℝ):=by exact_mod_cast hu.trans_lt hTw
  have hClock:timeValue (trajectory .forward z p u).2=timeValue z.2+(u:ℝ):=rfl
  refine ⟨u,?_,?_⟩
  · intro hIn
    have hI:timeValue (trajectory .forward z p u).2∈Icc (timeValue z.2) (timeValue z.2+(W:ℝ)):=by
      rw [hClock]
      exact ⟨by linarith [u.2],by linarith⟩
    exact (hActive ⟨hIn,hI⟩) (not_not.mp hHit)
  · intro t ht
    change timeValue z.2+(t:ℝ)<timeValue z.2+(W:ℝ)
    have htR:(t:ℝ)≤u:=by exact_mod_cast ht
    linarith

end Caloric.Actual
