import Caloric.ActualCutTimeNull
import Caloric.ActualSourceGaugeDimension

/-! Literal final bounded-domain null transfer once outer faces
are proved null and the active-strip geometric cover is supplied.
No finite-stage approximation or continuity-at-boundary premise.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1200000

theorem actual_local_gauge_assembly {n:ℕ}{I J:Type*}[Countable I][Countable J]
    (c:Clock){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω){z:SpaceTime n}(hz:z∈Ω)
    (D V:I→Set (SpaceTime n))(hD:∀i,IsClosed (D i))(hV:∀i,IsOpen (V i))
    (hLocal:∀i,Ω∩V i⊆(D i)ᶜ)
    (S:J→Set (SpaceTime n))(hS:∀j,MeasurableSet (S j))
    (B:Set (SpaceTime n))(hB:MeasurableSet B)
    (hFace:caloricMeasure (wienerMeasure n) c Ω z B=0)
    (hSeam:∀j,caloricMeasure (wienerMeasure n) c Ω z (S j)=0)
    (hCover:frontier Ω⊆B∪((⋃i,D i∩V i)∪⋃j,S j))
    (g:ℝ≥0∞→ℝ≥0∞)
    (hFull:∀i,∀y∉D i,caloricMeasure (wienerMeasure n) c (D i)ᶜ y≪actualGaugeHausdorff g):
    caloricMeasure (wienerMeasure n) c Ω z≪actualGaugeHausdorff g:=by
  let μ:=caloricMeasure (wienerMeasure n) c Ω z
  apply Measure.AbsolutelyContinuous.mk
  intro E hE h0
  have hDnull:∀i,μ (E∩D i∩V i)=0:=fun i=>
    actual_local_cut_obstacle_null c hΩ (hV i) (hD i) hz (hLocal i) hE (fun y hy=>hFull i y hy h0)
  have hUnion:μ (⋃i,E∩D i∩V i)=0:=measure_iUnion_null hDnull
  have hUnionS:μ (⋃j,S j)=0:=measure_iUnion_null hSeam
  have hExterior:μ (frontier Ω)ᶜ=0:=caloricMeasure_frontier_full (wienerLaw_actual n) hΩ hz
  have hSub:E⊆(frontier Ω)ᶜ∪(B∪((⋃i,E∩D i∩V i)∪⋃j,S j)):=by
    intro y hy
    by_cases hyF:y∈frontier Ω
    · rcases hCover hyF with hB'|hRest
      · exact Or.inr (Or.inl hB')
      · rcases hRest with hI|hJ
        · obtain ⟨i,hDi,hVi⟩:=mem_iUnion.mp hI
          exact Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨i,⟨hy,hDi⟩,hVi⟩)))
        · exact Or.inr (Or.inr (Or.inr hJ))
    · exact Or.inl hyF
  have hAll:μ ((frontier Ω)ᶜ∪(B∪((⋃i,E∩D i∩V i)∪⋃j,S j)))=0:=
    measure_union_null hExterior (measure_union_null hFace (measure_union_null hUnion hUnionS))
  exact measure_mono_null hSub hAll

end Caloric.Actual
