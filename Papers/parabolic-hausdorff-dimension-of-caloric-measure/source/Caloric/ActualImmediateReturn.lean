import Caloric.ActualPositivePastHit

/-! True immediate positive-time return and the actual germ criterion.
The positive lag is indispensable when the initial point is already on
the closed obstacle. All raw hit tests are countable compact intervals. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory
set_option maxHeartbeats 1500000

def actualHorizon (j:ℕ):ℝ≥0:=1/(j+1:ℝ≥0)

theorem actualHorizon_pos (j:ℕ):0<actualHorizon j:=by unfold actualHorizon;positivity

theorem actualHorizon_small {ε:ℝ≥0}(hε:0<ε):∃ j,actualHorizon j≤ε:=by
  obtain ⟨j,hj⟩:=exists_nat_gt ((ε:ℝ)⁻¹)
  refine ⟨j,?_⟩
  change (1:ℝ≥0)/((j:ℝ≥0)+1)≤ε
  apply (div_le_iff₀ (by positivity)).2
  have h:= (inv_lt_iff_one_lt_mul₀' (show 0<(ε:ℝ) from hε)).1 hj
  exact_mod_cast (show (1:ℝ)≤(ε:ℝ)*((j:ℝ)+1) by nlinarith)

theorem actualHorizon_antitone:Antitone actualHorizon:=by
  intro j k hjk
  unfold actualHorizon
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hjk)

def actualPositiveHit {n:ℕ}(c:Clock)(Ω:Set (SpaceTime n))(z:SpaceTime n)(s:ℝ≥0):Set (SpatialPath n):=
  {p|∃t:ℝ≥0,0<t∧t≤s∧t∈hitTimes c Ω z p}

def actualImmediateReturn {n:ℕ}(c:Clock)(Ω:Set (SpaceTime n))(z:SpaceTime n):Set (SpatialPath n):=
  {p|∀ε:ℝ≥0,0<ε→p∈actualPositiveHit c Ω z ε}

/-- A positive hit before b, seen entirely in the actual past up to s. -/
theorem actualPositiveHit_past {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n){b s:ℝ≥0}(hb:0<b)(hbs:b≤s):
    ∃ A:Set (CoordinatePast n s),MeasurableSet A∧actualPositiveHit c Ω z b=coordPast s ⁻¹' A:=by
  let a (k:ℕ):ℝ≥0:=min (actualHorizon k) b
  have ha (k:ℕ):0<a k:=lt_min (actualHorizon_pos k) hb
  have hab (k:ℕ):a k≤b:=min_le_right _ _
  let A:Set (CoordinatePast n s):=⋃ k:ℕ,pastIntervalHitEvent c Ω z s (a k) b (hab k) hbs
  refine ⟨A,MeasurableSet.iUnion (fun k=>pastIntervalHitEvent_measurable c Ω z s _ b _ hbs),?_⟩
  ext p
  constructor
  · rintro ⟨t,ht,htb,hHit⟩
    obtain ⟨k,hk⟩:=actualHorizon_small ht
    apply mem_iUnion.mpr
    exact ⟨k,(pastIntervalHitEvent_iff_hit hΩ hC z s (a k) b (hab k) hbs p).2
      ⟨t,⟨(min_le_left _ _).trans hk,htb⟩,hHit⟩⟩
  · intro hp
    obtain ⟨k,hk⟩:=mem_iUnion.mp hp
    obtain ⟨t,ht,hHit⟩:=(pastIntervalHitEvent_iff_hit hΩ hC z s (a k) b (hab k) hbs p).1 hk
    exact ⟨t,(ha k).trans_le ht.1,ht.2,hHit⟩

theorem actualPositiveHit_measurable {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n){b:ℝ≥0}(hb:0<b):
    MeasurableSet (actualPositiveHit c Ω z b):=by
  obtain ⟨A,hA,hEq⟩:=actualPositiveHit_past hΩ hC z hb le_rfl
  rw [hEq]
  exact (coordPast_measurable b) hA

theorem actualImmediateReturn_past {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n)(s:ℝ≥0)(hs:0<s):
    ∃ A:Set (CoordinatePast n s),MeasurableSet A∧actualImmediateReturn c Ω z=coordPast s ⁻¹' A:=by
  let b (j:ℕ):ℝ≥0:=min s (actualHorizon j)
  have hb (j:ℕ):0<b j:=lt_min hs (actualHorizon_pos j)
  choose A hA hEq using fun j=>actualPositiveHit_past hΩ hC z (hb j) (min_le_left s (actualHorizon j))
  refine ⟨⋂j:ℕ,A j,MeasurableSet.iInter hA,?_⟩
  ext p
  constructor
  · intro hp
    apply mem_iInter.mpr
    intro j
    have h:=hp (b j) (hb j)
    rwa [hEq j] at h
  · intro hp ε hε
    obtain ⟨j,hj⟩:=actualHorizon_small hε
    have hj':p∈actualPositiveHit c Ω z (b j):=by
      rw [hEq j]
      exact mem_iInter.mp hp j
    obtain ⟨t,ht,htb,hHit⟩:=hj'
    exact ⟨t,ht,htb.trans ((min_le_right _ _).trans hj),hHit⟩

theorem actualImmediateReturn_inter {n:ℕ}(c:Clock)(Ω:Set (SpaceTime n))(z:SpaceTime n):
    actualImmediateReturn c Ω z=⋂j:ℕ,actualPositiveHit c Ω z (actualHorizon j):=by
  ext p
  constructor
  · intro hp
    exact mem_iInter.2 fun j=>hp _ (actualHorizon_pos j)
  · intro hp ε hε
    obtain ⟨j,hj⟩:=actualHorizon_small hε
    obtain ⟨t,ht,htj,hHit⟩:=mem_iInter.mp hp j
    exact ⟨t,ht,htj.trans hj,hHit⟩

theorem actualImmediateReturn_measurable {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n):MeasurableSet (actualImmediateReturn c Ω z):=by
  rw [actualImmediateReturn_inter]
  exact MeasurableSet.iInter fun j=>actualPositiveHit_measurable hΩ hC z (actualHorizon_pos j)

theorem actualImmediateReturn_of_small_hits {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n){q:ℝ≥0∞}(hq:0<q)
    (hProb:∀s:ℝ≥0,0<s→q≤wienerMeasure n (actualPositiveHit c Ω z s)):
    wienerMeasure n (actualImmediateReturn c Ω z)=1:=by
  have hAnt:Antitone (fun j=>actualPositiveHit c Ω z (actualHorizon j)):=by
    intro j k hjk p hp
    obtain ⟨t,ht,hb,hHit⟩:=hp
    exact ⟨t,ht,hb.trans (actualHorizon_antitone hjk),hHit⟩
  have hM:q≤wienerMeasure n (actualImmediateReturn c Ω z):=by
    rw [actualImmediateReturn_inter,hAnt.measure_iInter (fun j=>
      (actualPositiveHit_measurable hΩ hC z (actualHorizon_pos j)).nullMeasurableSet)
      ⟨0,measure_ne_top _ _⟩]
    exact le_iInf fun j=>hProb _ (actualHorizon_pos j)
  rcases actualBrownian_germ_zero_one (actualImmediateReturn_past hΩ hC z) with h|h
  · exact False.elim (hq.not_ge (h ▸ hM))
  · exact h

end Caloric.Actual
