import Caloric.ActualFullFiniteFrame
import Caloric.ActualInteriorExhaustion
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Genuine stopped-history measurability for arbitrary finite
prefixes of nested first exits on the SAME Brownian path. On the
deterministic stopped cell τ≤s, all earlier exit times of shorter
lists are already known in coordPast s. The path event selecting a
prescribed sequence of older indices is a Borel predicate of this
finite elapsed time vector (for fixed actual clocks). Source-only.
-/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

def renewalWienerPast (n:ℕ)(s:ℝ≥0):MeasurableSpace (SpatialPath n):=
  MeasurableSpace.comap (coordPast s) inferInstance

/-- True finite-horizon truncation of an actual first exit is measurable
in exactly the raw coordinate σ-algebra at that horizon. -/
theorem renewal_truncated_exit_past {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty)(z:SpaceTime n)(s:ℝ≥0):
    Measurable[renewalWienerPast n s]
      (fun p=>min (exitTime .forward Ω z p) (s:ℝ≥0∞)):=by
  apply measurable_of_Iic
  intro R
  by_cases hR:(s:ℝ≥0∞)≤R
  · have he:(fun p:SpatialPath n=>min (exitTime .forward Ω z p) (s:ℝ≥0∞)) ⁻¹' Iic R=univ:=by
      ext p
      exact iff_true_intro ((min_le_right _ _).trans hR)
    rw [he]
    exact MeasurableSet.univ
  · have hsmall:R<(s:ℝ≥0∞):=lt_of_not_ge hR
    have hfin:R≠⊤:=ne_of_lt (hsmall.trans_le le_top)
    let r:=R.toNNReal
    have hr:(r:ℝ≥0∞)=R:=ENNReal.coe_toNNReal hfin
    have hrs:r≤s:=ENNReal.coe_le_coe.mp (hr.trans_le hsmall.le)
    have he:(fun p:SpatialPath n=>min (exitTime .forward Ω z p) (s:ℝ≥0∞)) ⁻¹' Iic R=
        coordPast s ⁻¹' (pastRestriction hrs ⁻¹' pastHitEvent .forward Ω z r):=by
      ext p
      change min (exitTime .forward Ω z p) (s:ℝ≥0∞)≤R↔_
      rw [min_le_iff,or_iff_left hR,←hr]
      have h:=finite_exit_event_past_preimage (c:=Clock.forward) hΩ hC z r
      change exitTime .forward Ω z p≤(r:ℝ≥0∞)↔
        pastRestriction hrs (coordPast s p)∈pastHitEvent .forward Ω z r
      rw [pastRestriction_coordPast]
      change p∈{p|exitTime .forward Ω z p≤(r:ℝ≥0∞)}↔p∈coordPast r ⁻¹' pastHitEvent .forward Ω z r
      rw [h]
    rw [he]
    exact ⟨_,(pastRestriction_measurable hrs) (pastHitEvent_measurable _ _ _ _),rfl⟩

/-- A genuine Borel past-readout of the truncated earlier exit.
No claim about first-hits of arbitrary discontinuous raw coordinates
is necessary (Doob–Dynkin on the actual coordinate map). -/
theorem renewal_truncated_exit_readout {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty)(z:SpaceTime n)(s:ℝ≥0):
    ∃ F:CoordinatePast n s→ℝ≥0∞,Measurable F∧
      ∀p,F (coordPast s p)=min (exitTime .forward Ω z p) (s:ℝ≥0∞):=by
  have h:=renewal_truncated_exit_past hΩ hC z s
  obtain ⟨F,hF,he⟩:=h.exists_eq_measurable_comp
  exact ⟨F,hF,fun p=>(congrFun he p).symm⟩

/-- Actual chain prefix event, defined from the earlier list exit
times and arbitrary Borel status tests for fixed clocks. -/
def renewalWienerPrefix {n N:ℕ}(Ω:Fin N→Set (SpaceTime n))
    (z:SpaceTime n)(B:Set (Fin N→ℝ≥0∞)):Set (SpatialPath n):=
  {p|(fun i=>exitTime .forward (Ω i) z p)∈B}

theorem renewalWienerPrefix_measurable {n N:ℕ}(Ω:Fin N→Set (SpaceTime n))
    (hΩ:∀i,IsOpen (Ω i))(z:SpaceTime n){B:Set (Fin N→ℝ≥0∞)}(hB:MeasurableSet B):
    MeasurableSet (renewalWienerPrefix Ω z B):=
  (measurable_pi_iff.mpr (fun i=>exitTime_measurable (hΩ i) z)) hB

/-- Actual prefix event on the current stopped cell is a measurable
event of the true finite Brownian past. Earlier shorter list
domains are contained in the current longer list's nonabsorbing
domain, hence their actual first exits are no later.
This argument handles simultaneous/tangential hits exactly. -/
theorem renewalWienerPrefix_stopped {n N:ℕ}{D:Set (SpaceTime n)}
    (hD:IsOpen D)(hDc:Dᶜ.Nonempty)(Ω:Fin N→Set (SpaceTime n))
    (hΩ:∀i,IsOpen (Ω i))(hΩc:∀i,(Ω i)ᶜ.Nonempty)
    (hSub:∀i,Ω i⊆D)(z:SpaceTime n)
    {B:Set (Fin N→ℝ≥0∞)}(hB:MeasurableSet B)(s:ℝ≥0):
    ∃ E:Set (CoordinatePast n s),MeasurableSet E∧
      renewalWienerPrefix Ω z B∩{p|exitTime .forward D z p≤(s:ℝ≥0∞)}=
        coordPast s ⁻¹' E:=by
  classical
  choose F hF hEq using fun i=>renewal_truncated_exit_readout (hΩ i) (hΩc i) z s
  let E:Set (CoordinatePast n s):=(fun q i=>F i q) ⁻¹' B∩pastHitEvent .forward D z s
  have hE:MeasurableSet E:=((measurable_pi_iff.mpr hF) hB).inter
    (pastHitEvent_measurable _ _ _ _)
  refine ⟨E,hE,?_⟩
  ext p
  have hExit:=finite_exit_event_past_preimage (c:=Clock.forward) hD hDc z s
  have hCell:coordPast s p∈pastHitEvent .forward D z s↔
      exitTime .forward D z p≤(s:ℝ≥0∞):=by
    change p∈coordPast s ⁻¹' pastHitEvent .forward D z s↔_
    rw [←hExit]
    rfl
  constructor
  · rintro ⟨hp,hs⟩
    have he:(fun i=>F i (coordPast s p))=(fun i=>exitTime .forward (Ω i) z p):=by
      funext i
      rw [hEq i p,min_eq_left ((exitTime_mono_domain (hΩ i) hD (hSub i) z p).trans hs)]
    exact ⟨by change (fun i=>F i (coordPast s p))∈B;rw [he];exact hp,hCell.mpr hs⟩
  · rintro ⟨hp,hs⟩
    have hs':exitTime .forward D z p≤(s:ℝ≥0∞):=hCell.mp hs
    have he:(fun i=>F i (coordPast s p))=(fun i=>exitTime .forward (Ω i) z p):=by
      funext i
      rw [hEq i p,min_eq_left ((exitTime_mono_domain (hΩ i) hD (hSub i) z p).trans hs')]
    refine ⟨?_,hs'⟩
    change (fun i=>F i (coordPast s p))∈B at hp
    rw [he] at hp
    exact hp

end Caloric.Actual
