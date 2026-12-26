import Directional.CompleteGapTransfer
namespace Directional
open Set Filter MeasureTheory Metric
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000

def quotientValues {D:ℕ} (S:Set (EVec D)) (L H:Form (EVec D)):Set ℝ:=
  {r|∃ u∈S,H u≠0∧r=L u/H u}

def FixedObservationCover {D:ℕ} (S:Set (EVec D)) (q K:ℕ):Prop:=
  ∀ L H:Form (EVec D),∀ U:Set ℝ,U⊆quotientValues S L H→BoundedReal U→GapCover q K U

/-- The paper's exact counterexample on the actual unit sphere.
The constructed countable family has exactly one accumulation point,
uniform complete-gap order ≤ 2 (stronger monotone, coincidence-free
sequences with constant 1/2), and every stage has actual finite
Kakeya witnesses with dyadic radii, log gain, and both maximal
operators fail all restricted weak estimates p≥1. -/
theorem actual_theorem_A {D:ℕ} (hD:3 ≤ D):
    ∃ (S:Set (EVec D)) (a:EVec D) (K:ℕ),S.Countable ∧
      (∀ u∈S,‖u‖=1) ∧ (∀ x:EVec D,AccPt x (𝓟 S)↔x=a) ∧
      FixedObservationCover S 2 K ∧
      (∀ n:ℕ,2 ≤ n→GeometricTubeWitness S n ((1/2:ℝ)^n)) ∧
      HasKakeyaType volume S ∧
      (∀ p C:ℝ,1 ≤ p→0 ≤ C→¬UniformWeakLine volume S p C ∧ ¬UniformWeakTube volume S p C):=by
  let S:=Example.directions hD
  let a:=Example.firstAxis hD
  let K:=gapBound 2 (Example.largeBound+1)
  refine ⟨S,a,K,Example.directions_countable hD,Example.directions_sphere hD,
    Example.actual_example_unique_accumulation hD,?_,?_,?_,?_⟩
  · intro L H U hU hB
    exact annOrder_complete_gap 2 _ (annOrder_monoSet (Example.actual_all_forms_annOrder hD L H) hU) hB
  · intro n hn
    exact Example.actual_example_geometric hD hn (by positivity)
  · exact actual_infinite_rank_hasKakeya (by omega) S (by norm_num:0<(1/10:ℝ)) (by norm_num)
      (Example.actual_example_infinite hD (by norm_num))
  · intro p C hp hC
    exact actual_infinite_rank_no_weak (by omega) S (by norm_num:0<(1/10:ℝ))
      (by norm_num) hp hC (Example.actual_example_infinite hD (by norm_num))

/-- Stronger actual statement: the explicit family uses the same
first-coordinate denominator for every depth, with quantitative
per-block tree precision rather than an arbitrary selected chart. -/
theorem actual_theorem_A_explicit {D:ℕ} (hD:3 ≤ D):
    FixedObservationCover (Example.directions hD) 2 (gapBound 2 (Example.largeBound+1)) ∧
    (∀ η:ℝ,0<η → treeWeight (Example.X hD) η (Example.directions hD)=⊤) ∧
    (∀ n:ℕ,2 ≤ n→HasTree (Example.X hD) (1/(400*(n:ℝ))) n (Example.directions hD)):=by
  refine ⟨?_,fun η hη=>Example.actual_example_fixed_denominator_infinite hD hη,
    fun _ hn=>Example.actual_example_tree hD hn⟩
  intro L H U hU hB
  exact annOrder_complete_gap 2 _ (annOrder_monoSet (Example.actual_all_forms_annOrder hD L H) hU) hB

end
end Directional
