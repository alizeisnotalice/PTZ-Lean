import Caloric.ActualNestedSurvival
import Caloric.ActualCoordinatePeriodicScale
import Caloric.ActualStripEscapeBound

/-! Actual one-strip absorption charge from the original scaled
fourteen-unit trial, subtracting genuine strip escape. The
pointwise receiver charges a hit of the full periodic set that
actually occurs before the cut, not an assumed independent test.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1600000

theorem actual_cut_survival_of_good_event {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {f:SpaceTime n→ℝ}(hf:Continuous f)(r:ℝ)(z:SpaceTime n)
    {A:Set (SpatialPath n)}(hA:MeasurableSet A){a:ℝ≥0∞}
    (hMass:a≤wienerMeasure n A)
    (hAbsorb:∀p∈A,∃u:ℝ≥0,trajectory .forward z p u∉Ω∧
      ∀t≤u,f (trajectory .forward z p t)<r):
    actualPhysicalHitKernel (actualOpenCut_open hΩ hf r) z Ω≤1-a:=by
  let U:=actualOpenCut Ω f r
  have hU:IsOpen U:=actualOpenCut_open hΩ hf r
  let P:=wienerMeasure n
  let S:Set (SpatialPath n):={p|exitTime .forward U z p≠⊤∧exitPoint .forward U z p∈Ω}
  have hSub:S⊆Aᶜ:=by
    intro p hp hIn
    obtain ⟨u,hu,hCut⟩:=hAbsorb p hIn
    have hT:exitTime .forward U z p≤(u:ℝ≥0∞):=
      exitTime_le_of_outside_at hU z p u (fun h=>hu h.1)
    let τ:ℝ≥0:=(exitTime .forward U z p).toNNReal
    have ht:τ≤u:=by
      exact_mod_cast (show (τ:ℝ≥0∞)≤(u:ℝ≥0∞) from by rw [ENNReal.coe_toNNReal hp.1];exact hT)
    have hAt:trajectory .forward z p τ∉U:=(exitTime_isLeast hU hp.1).1
    exact hAt ⟨hp.2,hCut τ ht⟩
  change actualPhysicalHitKernel hU z Ω≤_
  rw [actualPhysicalHitKernel_apply hU z hΩ.measurableSet]
  change P S≤1-a
  refine (measure_mono hSub).trans ?_
  rw [measure_compl hA (measure_ne_top _ _),measure_univ]
  exact tsub_le_tsub_left hMass _

/-- If full-set hit occurs by T and the path has not left the
active open strip by T, it must absorb before the next cut.
The difference event has probability at least q-e by actual
measure subtraction (no independent-exit assumption). -/
theorem actual_cut_survival_from_strip {n:ℕ}{Ω W D:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hW:IsOpen W)(hD:IsClosed D)
    {f:SpaceTime n→ℝ}(hf:Continuous f)(r:ℝ)(z:SpaceTime n)(T:ℝ≥0)
    (hActive:Ω∩W⊆Dᶜ)(hBefore:∀w∈W,f w<r)
    {q e:ℝ≥0∞}(hq:q≤wienerMeasure n {p|exitTime .forward Dᶜ z p≤(T:ℝ≥0∞)})
    (he:wienerMeasure n {p|exitTime .forward W z p≤(T:ℝ≥0∞)}≤e):
    actualPhysicalHitKernel (actualOpenCut_open hΩ hf r) z Ω≤1-(q-e):=by
  let P:=wienerMeasure n
  let A:Set (SpatialPath n):={p|exitTime .forward Dᶜ z p≤(T:ℝ≥0∞)}
  let B:Set (SpatialPath n):={p|exitTime .forward W z p≤(T:ℝ≥0∞)}
  have hA:MeasurableSet A:=measurableSet_le (exitTime_measurable hD.isOpen_compl _) measurable_const
  have hB:MeasurableSet B:=measurableSet_le (exitTime_measurable hW _) measurable_const
  have hAB:q-e≤P (A\B):=by
    have hM:P (A∩B)≤e:=(measure_mono inter_subset_right).trans he
    have hEq:P (A∩B)+P (A\B)=P A:=measure_inter_add_sdiff _ hB
    have hTotal:q≤P (A\B)+e:=by
      calc
        q≤P A:=hq
        _=P (A∩B)+P (A\B):=hEq.symm
        _≤P (A\B)+e:=by simpa only [add_comm] using add_le_add hM (le_refl (P (A\B)))
    exact tsub_le_iff_right.mpr hTotal
  apply actual_cut_survival_of_good_event hΩ hf r z (hA.diff hB) hAB
  intro p hp
  obtain ⟨u,hu,hHit⟩:=(exitTime_le_iff_hit hD.isOpen_compl z p T).mp hp.1
  have hStay:∀t≤T,trajectory .forward z p t∈W:=by
    intro t ht
    exact trajectory_before_exit_mem hW
      ((ENNReal.coe_le_coe.mpr ht).trans_lt (lt_of_not_ge hp.2))
  refine ⟨u,?_,fun t ht=>hBefore _ (hStay t (ht.trans hu))⟩
  intro hIn
  exact (hActive ⟨hIn,hStay u hu⟩) (not_not.mp hHit)

/-- Source spatial W/4096 scale and actual midpoint. The genuine
uniform source hit trial and stronger escape estimate are used
at exactly the same lag 14*(W/4096)^2. -/
theorem actual_source_spatial_cut_charge {n:ℕ}(i:Fin (n+1))
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hBase:∀z:SpaceTime 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward (actualPeriodicObstacle D)ᶜ z p≤14})
    {Ω:Set (SpaceTime (n+1))}(hΩ:IsOpen Ω)
    {f:SpaceTime (n+1)→ℝ}(hf:Continuous f)(r a:ℝ)(z:SpaceTime (n+1))
    (W:ℝ≥0)(hW:0<W)
    (hActive:Ω∩{y| |y.1 i-z.1 i|<(W:ℝ)/2}⊆
      (actualSourceScaledPeriodic i ((W/4096)^2) a D)ᶜ)
    (hBefore:∀y,|y.1 i-z.1 i|<(W:ℝ)/2→f y<r):
    actualPhysicalHitKernel (actualOpenCut_open hΩ hf r) z Ω≤1-(1/16384:ℝ≥0∞):=by
  let d:ℝ≥0:=(W/4096)^2
  have hd:0<d:=by unfold d;positivity
  let C:=actualSourceScaledPeriodic i d a D
  have hC:IsClosed C:=actualSourceScaledPeriodic_closed i d a hD hX hT
  let B:Set (SpaceTime (n+1)):={y| |y.1 i-z.1 i|<(W:ℝ)/2}
  have hB:IsOpen B:=isOpen_lt
    (((PiLp.continuous_apply 2 _ i).comp continuous_fst).sub continuous_const).abs continuous_const
  have hQ:=actualSourceScaledPeriodic_fourteen i hd a hD hX hT hBase .forward z
  have hQ':(1/8192:ℝ≥0∞)≤wienerMeasure (n+1)
    {p|exitTime .forward Cᶜ z p≤((14*d:ℝ≥0):ℝ≥0∞)}:=by simpa [C,mul_comm] using hQ
  have hE:=actualSourceStrip_escape_small i .forward z W hW
  have hE':wienerMeasure (n+1) {p|exitTime .forward B z p≤((14*d:ℝ≥0):ℝ≥0∞)}
    ≤(1/32768:ℝ≥0∞):=hE.le
  have h:=actual_cut_survival_from_strip hΩ hB hC hf r z (14*d) hActive hBefore hQ' hE'
  apply h.trans
  apply tsub_le_tsub_left
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_sub_of_le (by norm_num) (by finiteness)]
  norm_num [ENNReal.toReal_div]

end Caloric.Actual
