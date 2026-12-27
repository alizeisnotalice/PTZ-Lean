import Caloric.ActualPointThenAnchorBudget
import Caloric.ActualPointEarlyLaplace
import Caloric.ActualBlockWindowRestriction

/-! Genuine retained positive mass for the source lower
construction from (1,0). The early bound comes from the exact
point-hitting Laplace transform; the late lower bound comes
from the actual stopped first return and anchor. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1500000

theorem actual_lower_absorption_six {K:ℕ}(hK:16≤K)
    {C:Set (Spatial 1)}(hC:IsCompact C)(h0:renewalScalarPoint 0∈C)
    (onset:ℕ→ℤ→ℝ)(hSep:∀k i j,i<j→26*anchorRad (2*K) k≤onset k j-onset k i):
    (1/16384:ℝ≥0∞)<wienerMeasure 1
      {p|exitTime .forward (compactAbsorbingTarget C (2*K) 1 onset none)ᶜ renewalRightPole p≤6}:=by
  let D:=compactAbsorbingTarget C (2*K) 1 onset none
  have hD:IsClosed D:=compactAbsorbingTarget_closed hC.isClosed _ _ _ _
  apply actual_point_then_anchor_six_strict hD.isOpen_compl (renewalScalarPoint 1) 0 (renewalScalarPoint 0)
    (by norm_num [renewalScalarPoint_coordinate])
  intro u hu
  have h:=actual_literal_anchor_hit hK .forward (a:=1) (by norm_num) onset
    (by simpa only [NNReal.coe_one,one_mul,mul_one] using hSep) hC h0 none (u:ℝ)
  simpa only [D,NNReal.coe_one,ENNReal.coe_one,mul_one,zero_add] using h

theorem actual_lower_absorption_early {K:ℕ}
    {C:Set (Spatial 1)}(hC:IsCompact C)(h0:renewalScalarPoint 0∈C)(hLeft:∀x∈C,x 0≤0)
    (onset:ℕ→ℤ→ℝ):
    wienerMeasure 1 {p|exitTime .forward (compactAbsorbingTarget C (2*K) 1 onset none)ᶜ renewalRightPole p
      ≤((1/128:ℝ≥0):ℝ≥0∞)}≤ENNReal.ofReal (exp (-32)):=by
  let D:=compactAbsorbingTarget C (2*K) 1 onset none
  have hD:IsClosed D:=compactAbsorbingTarget_closed hC.isClosed _ _ _ _
  refine (measure_mono_ae (μ:=wienerMeasure 1) (t:={p|pointReturnTime (renewalScalarPoint 0) renewalRightPole p≤((1/128:ℝ≥0):ℝ≥0∞)}) ?_).trans ?_
  · filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp hHit
    have hSub:actualStaticCarrierDomain C⊆Dᶜ:=by
      intro y hy hD'
      exact hy hD'.1
    have hL:=exitTime_mono_domain (c:=.forward) (actualStaticCarrierDomain_open hC.isClosed) hD.isOpen_compl hSub renewalRightPole p
    rw [actualStaticExit_eq_zero_return hC.isClosed h0 hLeft p hp] at hL
    exact hL.trans hHit
  · exact actualPointTimeLaw_unit_early (renewalScalarPoint 0) renewalRightPole (by norm_num [renewalRightPole,renewalScalarPoint_coordinate])

theorem actualRightPole_time_sublevel {D:Set (SpaceTime 1)}(hD:IsClosed D)(r:ℝ≥0):
    caloricMeasure (wienerMeasure 1) .forward Dᶜ renewalRightPole {y|timeValue y.2≤(r:ℝ)}=
      wienerMeasure 1 {p|exitTime .forward Dᶜ renewalRightPole p≤(r:ℝ≥0∞)}:=by
  have hE:MeasurableSet {y:SpaceTime 1|timeValue y.2≤(r:ℝ)}:=
    measurableSet_le (continuous_timeValue.measurable.comp measurable_snd) measurable_const
  rw [caloricMeasure_finiteExitTarget _ .forward hD.isOpen_compl renewalRightPole hE]
  congr 1
  ext p
  let τ:=exitTime .forward Dᶜ renewalRightPole p
  change (τ≠⊤∧timeValue (exitPoint .forward Dᶜ renewalRightPole p).2≤(r:ℝ))↔τ≤(r:ℝ≥0∞)
  have he:timeValue (exitPoint .forward Dᶜ renewalRightPole p).2=(τ.toNNReal:ℝ):=by
    unfold exitPoint trajectory renewalRightPole
    simp [clockTime,τ,renewalRightPole]
  rw [he]
  constructor
  · rintro ⟨hF,h⟩
    rw [←ENNReal.coe_toNNReal hF]
    exact_mod_cast h
  · intro h
    have hF:=ne_top_of_le_ne_top ENNReal.coe_ne_top h
    refine ⟨hF,?_⟩
    rw [←ENNReal.coe_toNNReal hF] at h
    exact_mod_cast h

theorem actual_lower_retained_interval_mass {K:ℕ}(hK:16≤K)
    {C:Set (Spatial 1)}(hC:IsCompact C)(h0:renewalScalarPoint 0∈C)(hLeft:∀x∈C,x 0≤0)
    (onset:ℕ→ℤ→ℝ)(hSep:∀k i j,i<j→26*anchorRad (2*K) k≤onset k j-onset k i):
    (1/32768:ℝ≥0∞)<caloricMeasure (wienerMeasure 1) .forward
      (compactAbsorbingTarget C (2*K) 1 onset none)ᶜ renewalRightPole (actualTimeBand (1/128) 6):=by
  let D:=compactAbsorbingTarget C (2*K) 1 onset none
  have hD:IsClosed D:=compactAbsorbingTarget_closed hC.isClosed _ _ _ _
  let μ:=caloricMeasure (wienerMeasure 1) .forward Dᶜ renewalRightPole
  let A:=actualTimeBand (n:=1) (1/128) 6
  let B:Set (SpaceTime 1):={y|timeValue y.2≤(1/128:ℝ)}
  let F:Set (SpaceTime 1):={y|timeValue y.2≤6}
  have hEarly:μ B<1/65536:=by
    unfold μ B
    rw [show (1/128:ℝ)=((1/128:ℝ≥0):ℝ) by norm_num,actualRightPole_time_sublevel hD (1/128)]
    exact (actual_lower_absorption_early (K:=K) hC h0 hLeft onset).trans_lt actual_lower_exp_small
  have hLate:(1/16384:ℝ≥0∞)<μ F:=by
    unfold μ F
    rw [show (6:ℝ)=((6:ℝ≥0):ℝ) by norm_num,actualRightPole_time_sublevel hD 6]
    exact actual_lower_absorption_six hK hC h0 onset hSep
  have hSub:F⊆A∪B:=by
    intro y hy
    by_cases h:(1/128:ℝ)≤timeValue y.2
    · exact Or.inl ⟨h,hy⟩
    · exact Or.inr (le_of_lt (lt_of_not_ge h))
  have hUnion:μ F≤μ A+μ B:=(measure_mono hSub).trans (measure_union_le _ _)
  by_contra! hn
  have hSum:μ A+μ B≤(1/32768:ℝ≥0∞)+1/65536:=add_le_add hn hEarly.le
  have hNum:(1/32768:ℝ≥0∞)+1/65536≤1/16384:=by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]
  exact (hLate.trans_le (hUnion.trans hSum)).not_ge hNum

/-- Actual exhausted retained sequence has one member with
strictly positive mass in the same literal interval. -/
theorem actual_lower_choose_retained_interval (μ:Measure (SpaceTime 1))(σ:ℕ→Measure (SpaceTime 1))
    (hExh:∀E:Set (SpaceTime 1),MeasurableSet E→(⨆N,σ N E)=μ E)
    (hMass:(1/32768:ℝ≥0∞)<μ (actualTimeBand (1/128) 6)):
    ∃N,(1/32768:ℝ≥0∞)<(σ N).restrict (actualTimeBand (1/128) 6) univ:=by
  rw [←hExh _ (actualTimeBand_closed _ _).measurableSet,lt_iSup_iff] at hMass
  obtain ⟨N,hN⟩:=hMass
  exact ⟨N,by rwa [Measure.restrict_apply_univ]⟩

end Caloric.Actual
