import Caloric.ActualParabolic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Continuity

/-! Actual geometric and Borel--Cantelli receiver for the source selection lemma.
The finite stage and limiting laws are pushforwards of the very same
sample paths. The selected submeasures retain samples without any
renormalization. All probability estimates used later must be proved on
these actual events; this receiver alone is not the source selection lemma. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric
variable {X Y:Type*}[MeasurableSpace X][PseudoMetricSpace Y][MeasurableSpace Y][BorelSpace Y][SecondCountableTopology Y]

lemma actual_ball_mass_measurable (ν:Measure Y)[SFinite ν](r:ℝ):
    Measurable (fun z:Y=>ν (ball z r)) := by
  let E:Set (Y×Y):={p|dist p.2 p.1<r}
  have hE:MeasurableSet E:=measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const
  exact measurable_measure_prodMk_left (ν:=ν) hE

def selectionStageLaw (μ:Measure X)(Z:X→Y)(W:Set X):Measure Y := Measure.map Z (μ.restrict W)

def selectionStageGood (μ:Measure X)(Zj Zlim:X→Y)(W:Set X)(R:ℝ)(A:ℝ≥0∞):Set X :=
  {x|x∈W ∧ dist (Zlim x) (Zj x)≤R/8 ∧ selectionStageLaw μ Zj W (ball (Zj x) (3*R))≤A}

lemma selectionStageGood_measurable (μ:Measure X)[IsFiniteMeasure μ]
    {Zj Zlim:X→Y}(hZj:Measurable Zj)(hZlim:Measurable Zlim){W:Set X}(hW:MeasurableSet W)(R:ℝ)(A:ℝ≥0∞):
    MeasurableSet (selectionStageGood μ Zj Zlim W R A) := by
  let ν:=selectionStageLaw μ Zj W
  haveI : IsFiniteMeasure ν := by unfold ν selectionStageLaw;infer_instance
  have hM : Measurable (fun z:Y=>ν (ball z (3*R))) := actual_ball_mass_measurable ν _
  exact hW.inter ((measurableSet_le (hZlim.dist hZj) measurable_const).inter
    (measurableSet_le (hM.comp hZj) measurable_const))

/-- Every genuine retained-limit ball is transported into one genuine
finite-stage ball with a known local mass, by the triangle inequality.
The witness is an actual retained sample, not a nearest-point selector. -/
theorem actual_retained_limit_ball_bound (μ:Measure X)
    {Zj Zlim:X→Y}(hZj:Measurable Zj)(hZlim:Measurable Zlim){W G:Set X}
    (hW:MeasurableSet W)(hG:MeasurableSet G){R r:ℝ}(hR:0<R)(hr:0<r)(hrR:2*r≤R)
    {A:ℝ≥0∞}(hGood:G⊆selectionStageGood μ Zj Zlim W R A)(z:Y):
    Measure.map Zlim (μ.restrict G) (ball z r)≤A := by
  rw [Measure.map_apply hZlim measurableSet_ball,Measure.restrict_apply (hZlim measurableSet_ball)]
  let E:=Zlim⁻¹'ball z r∩G
  change μ E≤A
  by_cases hE:E.Nonempty
  · obtain ⟨x0,hx0⟩:=hE
    have h0:=hGood hx0.2
    have hIn:E⊆Zj⁻¹'ball (Zj x0) (3*R)∩W := by
      intro x hx
      have hi:=hGood hx.2
      refine ⟨?_,hi.1⟩
      change dist (Zj x) (Zj x0)<3*R
      have hz : dist (Zlim x) z<r:=hx.1
      have hz0 : dist (Zlim x0) z<r:=hx0.1
      have hA:=dist_triangle (Zj x) (Zlim x) (Zj x0)
      have hB:=dist_triangle (Zlim x) z (Zj x0)
      have hC:=dist_triangle z (Zlim x0) (Zj x0)
      rw [dist_comm (Zj x) (Zlim x)] at hA
      rw [dist_comm z (Zlim x0)] at hC
      linarith [hi.2.1,h0.2.1]
    apply (measure_mono hIn).trans
    have hA:=h0.2.2
    unfold selectionStageLaw at hA
    rw [Measure.map_apply hZj measurableSet_ball,Measure.restrict_apply (hZj measurableSet_ball)] at hA
    exact hA
  · have hEmpty:E=∅:=Set.not_nonempty_iff_eq_empty.mp hE
    rw [hEmpty,measure_empty]
    exact zero_le

def selectionRetained (G:ℕ→Set X)(N:ℕ):Set X := ⋂ j,⋂ (_:N≤j),G j

lemma selectionRetained_measurable {G:ℕ→Set X}(hG:∀j,MeasurableSet (G j))(N:ℕ):
    MeasurableSet (selectionRetained G N) := MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>hG j

lemma selectionRetained_monotone (G:ℕ→Set X):Monotone (selectionRetained G) := by
  intro N M hNM x hx
  unfold selectionRetained at *
  simp only [mem_iInter] at hx ⊢
  exact fun j hj=>hx j (hNM.trans hj)

lemma selectionRetained_subset {G:ℕ→Set X}{N j:ℕ}(hNj:N≤j):selectionRetained G N⊆G j := by
  intro x hx
  unfold selectionRetained at hx
  simp only [mem_iInter] at hx
  exact hx j hNj

/-- Literal first Borel--Cantelli: the retained sets exhaust almost
all samples, with no independence assumption whatsoever. -/
theorem actual_selection_retained_exhausts (μ:Measure X){G:ℕ→Set X}
    (h:∑'j,μ (G j)ᶜ≠⊤):∀ᵐx∂μ,x∈⋃ N,selectionRetained G N := by
  filter_upwards [ae_finite_setOfPred_mem (μ:=μ) (s:=fun j=>(G j)ᶜ) h] with x hx
  obtain ⟨N,hN⟩:=hx.bddAbove
  apply mem_iUnion.mpr
  use N+1
  unfold selectionRetained
  simp only [mem_iInter]
  intro j hj
  by_contra hbad
  have hjb:j∈{i:ℕ|x∈(G i)ᶜ}:=hbad
  have hUpper:=hN hjb
  omega

/-- Genuine increasing finite output submeasures with total limiting
law by continuity from below. Every measurable output set is handled
simultaneously, not through a countable test family approximation. -/
theorem actual_selection_output_exhausts (μ:Measure X){Zlim:X→Y}(hZlim:Measurable Zlim)
    {G:ℕ→Set X}(hG:∀j,MeasurableSet (G j))(h:∑'j,μ (G j)ᶜ≠⊤):
    let σ(N:ℕ):Measure Y:=Measure.map Zlim (μ.restrict (selectionRetained G N))
    Monotone σ∧(∀N,σ N≤Measure.map Zlim μ)∧
    ∀E:Set Y,MeasurableSet E→(⨆N,σ N E)=Measure.map Zlim μ E := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · intro N M hNM
    exact Measure.map_mono (Measure.restrict_mono (selectionRetained_monotone G hNM) le_rfl) hZlim
  · intro N
    exact Measure.map_mono Measure.restrict_le_self hZlim
  · intro E hE
    simp_rw [Measure.map_apply hZlim hE,Measure.restrict_apply (hZlim hE)]
    have hMon:Monotone (fun N=>Zlim⁻¹'E∩selectionRetained G N) :=
      fun _ _ hNM=>inter_subset_inter_right _ (selectionRetained_monotone G hNM)
    rw [←hMon.measure_iUnion]
    apply measure_congr
    filter_upwards [actual_selection_retained_exhausts μ h] with x hx
    simp only [mem_iUnion,mem_inter_iff]
    constructor
    · exact fun ⟨N,hx⟩=>hx.1
    · intro hIn
      obtain ⟨N,hN⟩:=mem_iUnion.mp hx
      exact ⟨N,hIn,hN⟩

end Caloric.Actual
