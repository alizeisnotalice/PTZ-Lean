import Caloric.ActualPocketDensity

/-! True left interval law by the actual reflected Wiener path law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def intervalLeftTimeLaw (a b : ℝ) (z : SpaceTime 1) : Measure ℝ :=
  Measure.map (fun p : SpatialPath 1=>(exitTime .forward (intervalDomain a b) z p).toReal)
    ((wienerMeasure 1).restrict
      {p|exitTime .forward (intervalDomain a b) z p≠⊤ ∧ exactIntervalEnd a b z p=a})

theorem actual_interval_reflect_time (a b : ℝ) (z : SpaceTime 1) (p : SpatialPath 1) :
    exitTime .forward (intervalDomain (-b) (-a)) (-z.1,z.2) (-p)=
      exitTime .forward (intervalDomain a b) z p := by
  have he : hitTimes .forward (intervalDomain (-b) (-a)) (-z.1,z.2) (-p)=
      hitTimes .forward (intervalDomain a b) z p := by
    ext t
    change ¬((-z.1+√(2:ℝ) • (-p) t) 0∈Ioo (-b) (-a)) ↔
      ¬((z.1+√(2:ℝ) • p t) 0∈Ioo a b)
    have hs : -z.1+√(2:ℝ) • (-p) t=-(z.1+√(2:ℝ) • p t) := by
      simp only [ContinuousMap.neg_apply,smul_neg];abel
    rw [hs]
    simp [neg_lt_neg_iff,and_comm]
  unfold exitTime
  rw [he]

theorem actual_interval_reflect_end (a b : ℝ) (z : SpaceTime 1) (p : SpatialPath 1) :
    exactIntervalEnd (-b) (-a) (-z.1,z.2) (-p)= -exactIntervalEnd a b z p := by
  unfold exactIntervalEnd
  rw [actual_interval_reflect_time]
  simp [physicalPos,ContinuousMap.neg_apply,smul_neg] <;> ring

theorem intervalLeft_reflect_law (a b : ℝ) (z : SpaceTime 1) :
    intervalLeftTimeLaw a b z=intervalRightTimeLaw (-b) (-a) (-z.1,z.2) := by
  let P := wienerMeasure 1
  let F (p : SpatialPath 1) := -p
  let A := {p : SpatialPath 1|exitTime .forward (intervalDomain a b) z p≠⊤∧exactIntervalEnd a b z p=a}
  let A' := {p : SpatialPath 1|exitTime .forward (intervalDomain (-b) (-a)) (-z.1,z.2) p≠⊤∧
    exactIntervalEnd (-b) (-a) (-z.1,z.2) p= -a}
  have hA' : MeasurableSet A' := (measurableSet_eq_fun
    (exitTime_measurable (intervalDomain_open (-b) (-a)) (-z.1,z.2)) measurable_const).compl.inter
    (measurableSet_eq_fun (exactIntervalEnd_measurable _ _ _) measurable_const)
  have hF : Measurable F := spatialPath_neg_measurable
  have he : F ⁻¹' A'=A := by ext p;simp [F,A,A',actual_interval_reflect_time,actual_interval_reflect_end]
  have hm : Measure.map F P=P := actual_wiener_neg (wienerLaw_actual 1)
  let τ (p : SpatialPath 1) := (exitTime .forward (intervalDomain a b) z p).toReal
  let τ' (p : SpatialPath 1) := (exitTime .forward (intervalDomain (-b) (-a)) (-z.1,z.2) p).toReal
  have hτ' : Measurable τ' := ENNReal.measurable_toReal.comp
    (exitTime_measurable (intervalDomain_open (-b) (-a)) (-z.1,z.2))
  unfold intervalLeftTimeLaw intervalRightTimeLaw
  change Measure.map τ (P.restrict A)=Measure.map τ' (P.restrict A')
  calc
    _=Measure.map (τ' ∘ F) (P.restrict A) := by
      congr 1
      funext p
      exact congrArg ENNReal.toReal (actual_interval_reflect_time a b z p).symm
    _=Measure.map τ' (Measure.map F (P.restrict A)) := (Measure.map_map hτ' hF).symm
    _=Measure.map τ' ((Measure.map F P).restrict A') := by rw [Measure.restrict_map hF hA',he]
    _=_ := by rw [hm]

theorem actual_left_pocket_density_bound {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b) :
    ∀ᵐ t ∂volume,0<t→(intervalLeftTimeLaw a b z).rnDeriv volume t≤
      ENNReal.ofReal (8*(b-a)^2/(π^3*t^2)) := by
  rw [intervalLeft_reflect_law]
  have hZ : (-z.1,z.2)∈intervalDomain (-b) (-a) := by
    change (-z.1:Spatial 1) 0∈Ioo (-b) (-a)
    simp [hz.1,hz.2]
  have h := actual_right_pocket_density_bound hZ
  simpa [actualPocketRightDensity,sub_eq_add_neg,add_comm] using h

end Caloric.Actual
