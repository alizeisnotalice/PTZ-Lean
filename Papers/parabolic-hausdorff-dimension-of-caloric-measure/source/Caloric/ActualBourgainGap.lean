import Caloric.ActualHarmonicLine

/-! Exact optimal-gap algebra for the real supremum of actual measures.
The class parameter is a genuine predicate on spatial-time open domains;
instantiation with BG's analytic regular-outside-polar predicate is
performed only after that predicate is constructed. This does not
assert any analytic regularity or polar condition by definition. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set MeasureTheory ProbabilityTheory Metric

def caloricDimensionInClass (n : ℕ) (eligible : Set (SpaceTime n)→Prop)
    (c : Clock) : ℝ≥0∞ :=
  sSup {d | ∃ Ω : Set (SpaceTime n),∃ z∈Ω,IsOpen Ω ∧ IsConnected Ω ∧
    eligible Ω ∧ caloricMeasure (wienerMeasure n) c Ω z ≠ 0 ∧
    d=upperMeasureDim (caloricMeasure (wienerMeasure n) c Ω z)}

def caloricBourgainGap (n : ℕ) (eligible : Set (SpaceTime n)→Prop) (c : Clock) : ℝ :=
  (n:ℝ)+2-(caloricDimensionInClass n eligible c).toReal

theorem caloricDimensionInClass_le {n : ℕ} (hn : 0<n)
    (eligible : Set (SpaceTime n)→Prop) (c : Clock) :
    caloricDimensionInClass n eligible c≤(n:ℝ≥0∞)+2 := by
  apply sSup_le
  rintro d ⟨Ω,z,hz,hΩ,hconn,helig,hμ,rfl⟩
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    (actual_upperDim_le_ambient hn (caloricMeasure (wienerMeasure n) c Ω z))

theorem caloricDimensionInClass_ne_top {n : ℕ} (hn : 0<n)
    (eligible : Set (SpaceTime n)→Prop) (c : Clock) :
    caloricDimensionInClass n eligible c≠∞ :=
  ne_top_of_le_ne_top (by simp) (caloricDimensionInClass_le hn eligible c)

/-- A literal regular-class bounded witness with positive-part lower
dimension strictly exceeding n+1+1/26000 gives the strict optimal-gap
comparison. The witness's analytic eligibility is NOT supplied by the
lower-dimension estimate; it must be proved separately. -/
theorem caloricBourgainGap_strict_of_actual_witness {n : ℕ} (hn : 0<n)
    {eligible : Set (SpaceTime n)→Prop} (c : Clock)
    {Ω : Set (SpaceTime n)} {z : SpaceTime n}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (hz : z∈Ω) (hclass : eligible Ω)
    (hμ : caloricMeasure (wienerMeasure n) c Ω z≠0)
    (hLower : ENNReal.ofReal ((n:ℝ)+1+1/26000)<
      lowerMeasureDim (caloricMeasure (wienerMeasure n) c Ω z)) :
    caloricBourgainGap n eligible c < 1-1/26000 := by
  have hCarrier : upperMeasureDim (caloricMeasure (wienerMeasure n) c Ω z)≤
      caloricDimensionInClass n eligible c := by
    apply le_sSup
    exact ⟨Ω,z,hz,hΩ,hconn,hclass,hμ,rfl⟩
  have hlt : ENNReal.ofReal ((n:ℝ)+1+1/26000)<
      caloricDimensionInClass n eligible c :=
    hLower.trans_le ((lowerDim_le_upperDim hμ).trans hCarrier)
  have hltReal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
    (caloricDimensionInClass_ne_top hn eligible c)).mpr hlt
  rw [ENNReal.toReal_ofReal (by positivity)] at hltReal
  unfold caloricBourgainGap
  linarith

theorem corollary_gap_strict_one_of_actual_witness
    {eligible : Set (SpaceTime 1)→Prop} (c : Clock)
    {Ω : Set (SpaceTime 1)} {z : SpaceTime 1}
    (hΩ : IsOpen Ω) (hconn : IsConnected Ω) (hz : z∈Ω) (hclass : eligible Ω)
    (hμ : caloricMeasure (wienerMeasure 1) c Ω z≠0)
    (hLower : ENNReal.ofReal (2+1/26000)<
      lowerMeasureDim (caloricMeasure (wienerMeasure 1) c Ω z)) :
    caloricBourgainGap 1 eligible c < 1-1/26000 ∧
      (1-1/26000:ℝ)<harmonicGap 1 ∧ harmonicGap 1=1 := by
  refine ⟨caloricBourgainGap_strict_of_actual_witness (by norm_num) c hΩ hconn hz hclass hμ ?_,
    ?_,harmonicGap_one⟩
  · convert hLower using 1 <;> norm_num
  · rw [harmonicGap_one]
    norm_num

#print axioms caloricBourgainGap_strict_of_actual_witness
#print axioms corollary_gap_strict_one_of_actual_witness
end Caloric.Actual
