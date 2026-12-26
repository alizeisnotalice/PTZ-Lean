import Directional.ActualArcs
namespace Directional
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume : Measure Phase) := ⟨by simp⟩

/-- Actual independent product of the circle coordinate at each internal
vertex. There are 2^n−1 factors, not independent coordinates for the
two sibling edges. -/
def PhaseSpace : ℕ → Type
  | 0 => Unit
  | n+1 => Phase × (PhaseSpace n × PhaseSpace n)

instance phaseMeasurable : (n:ℕ)→MeasurableSpace (PhaseSpace n)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n+1 => by
    letI:=phaseMeasurable n
    exact inferInstanceAs (MeasurableSpace (Phase × (PhaseSpace n × PhaseSpace n)))

def phaseMeasure : (n:ℕ) → Measure (PhaseSpace n)
  | 0 => Measure.dirac ()
  | n+1 => (volume:Measure Phase).prod ((phaseMeasure n).prod (phaseMeasure n))

instance phaseProbability : (n:ℕ) → IsProbabilityMeasure (phaseMeasure n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | n+1 => by
    letI:=phaseProbability n
    exact inferInstanceAs (IsProbabilityMeasure ((volume:Measure Phase).prod
      ((phaseMeasure n).prod (phaseMeasure n))))

def accessible : (n:ℕ) → ℝ → ℝ → Set (PhaseSpace n)
  | 0,_,_ => univ
  | n+1,e,x =>
    (edgeArc e x false ×ˢ (accessible n e x ×ˢ univ)) ∪
    (edgeArc e x true ×ˢ (univ ×ˢ accessible n e x))

theorem accessible_measurable (n:ℕ) (e x:ℝ):MeasurableSet (accessible n e x):=by
  induction n with
  | zero=> exact MeasurableSet.univ
  | succ n ih =>
    exact ((edgeArc_open e x false).measurableSet.prod (ih.prod MeasurableSet.univ)).union
      ((edgeArc_open e x true).measurableSet.prod (MeasurableSet.univ.prod ih))

lemma edgeArc_mass_real {e x:ℝ} (he:0≤e) (he1:e<1/4) (i:Bool):
    (volume:Measure Phase).real (edgeArc e x i)=1/2-2*e:=by
  rw [measureReal_def,edgeArc_mass he he1 i,ENNReal.toReal_ofReal (by linarith)]

/-- Literal Lemma 7.1: one parent phase and two independent actual
subtree phase samples, exact union inclusion-exclusion. -/
theorem actual_survival_vertex {L R:Type*} [MeasurableSpace L] [MeasurableSpace R]
    (μ:Measure L) (ν:Measure R) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U:Set L) (W:Set R) (hU:MeasurableSet U) (hW:MeasurableSet W)
    {e x:ℝ} (he:0≤e) (he1:e<1/4):
    ((volume:Measure Phase).prod (μ.prod ν)).real
      ((edgeArc e x false ×ˢ (U ×ˢ univ)) ∪ (edgeArc e x true ×ˢ (univ ×ˢ W))) =
      (1/2-2*e)*(μ.real U+ν.real W)-edgeOverlap e x*μ.real U*ν.real W := by
  let A := edgeArc e x false ×ˢ (U ×ˢ (univ:Set R))
  let B := edgeArc e x true ×ˢ ((univ:Set L) ×ˢ W)
  have hB:MeasurableSet B:=(edgeArc_open e x true).measurableSet.prod (MeasurableSet.univ.prod hW)
  have hInter:A∩B=(edgeArc e x false∩edgeArc e x true) ×ˢ (U ×ˢ W):=by
    ext p
    simp [A,B,mem_prod]
    tauto
  let μ₀:Measure (Phase × (L×R)) := (volume:Measure Phase).prod (μ.prod ν)
  have h:=measureReal_union_add_inter (μ:=μ₀) (s:=A) hB
  rw [hInter] at h
  dsimp [μ₀,A,B] at h
  have hu : μ.real (univ:Set L)=1:=by simp [measureReal_def]
  have hw : ν.real (univ:Set R)=1:=by simp [measureReal_def]
  simp only [measureReal_prod_prod,hu,hw,mul_one,one_mul] at h
  rw [edgeArc_mass_real he he1 false,edgeArc_mass_real he he1 true] at h
  change _+edgeOverlap e x*(μ.real U*ν.real W)=_ at h
  nlinarith [h]

def survivalProb (e x:ℝ) (n:ℕ):ℝ := (phaseMeasure n).real (accessible n e x)

theorem actual_survival_zero (e x:ℝ):survivalProb e x 0=1:=by simp [survivalProb,accessible]

theorem actual_survival_rec {e x:ℝ} (he:0≤e) (he1:e<1/4) (n:ℕ):
    survivalProb e x (n+1)=(1-4*e)*survivalProb e x n-edgeOverlap e x*(survivalProb e x n)^2:=by
  unfold survivalProb
  rw [show (phaseMeasure (n+1)).real (accessible (n+1) e x)=
    ((volume:Measure Phase).prod ((phaseMeasure n).prod (phaseMeasure n))).real
      ((edgeArc e x false ×ˢ (accessible n e x ×ˢ univ)) ∪
       (edgeArc e x true ×ˢ (univ ×ˢ accessible n e x))) from rfl]
  rw [actual_survival_vertex _ _ _ _ (accessible_measurable n e x) (accessible_measurable n e x) he he1]
  ring

theorem actual_survival_bounds (e x:ℝ) (n:ℕ):0≤survivalProb e x n ∧ survivalProb e x n≤1:=by
  constructor
  · exact ENNReal.toReal_nonneg
  · unfold survivalProb
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)

end
end Directional
