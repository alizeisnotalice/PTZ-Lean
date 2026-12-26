import Directional.ActualWeakObstruction
namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

lemma lineMax_mono {S T:Set V} (hST:S⊆T) (f:V→ℝ≥0∞) (x:V):
    lineMax S f x≤lineMax T f x:=by
  refine iSup_le (fun u=>iSup_le (fun t=>?_))
  exact lineAverage_le T f x (hST u.property) t.property

lemma tubeMax_mono (μ:Measure V) {S T:Set V} (hST:S⊆T) (f:V→ℝ≥0∞) (x:V):
    tubeMax μ S f x≤tubeMax μ T f x:=by
  refine iSup_le (fun P=>?_ )
  obtain ⟨u,hu,b,hb,he⟩:=P.property.2.1
  let Q:{P:ActualTube V // tubeProper P ∧ axisAllowed T P.displacement ∧ x∈P.set 1}:=
    ⟨P.val,P.property.1,⟨u,hST hu,b,hb,he⟩,P.property.2.2⟩
  exact le_iSup (fun Q:{P:ActualTube V // tubeProper P ∧ axisAllowed T P.displacement ∧ x∈P.set 1}=>
    tubeAverage μ f Q.val) Q

def finiteAxes {S:Set V} (W:Finset S):Finset V:=W.map ⟨Subtype.val,Subtype.val_injective⟩
lemma finiteAxes_subset {S:Set V} (W:Finset S):(↑(finiteAxes W):Set V)⊆S:=by
  intro u hu
  obtain ⟨s,hs,rfl⟩:=Finset.mem_map.mp hu
  exact s.property
lemma finiteAxes_mono {S:Set V} {U W:Finset S} (h:U⊆W):
    (↑(finiteAxes U):Set V)⊆↑(finiteAxes W):=Finset.map_subset_map.mpr h

/-- Level sets are exactly the directed union of the finite-axis level
sets. The argument covers all nonnegative inputs and all thresholds,
without assuming measurability or a maximizing direction. -/
theorem lineMax_level_finite (S:Set V) (f:V→ℝ≥0∞) (α:ℝ≥0∞):
    {x|α<lineMax S f x}=⋃ W:Finset S,{x|α<lineMax (↑(finiteAxes W):Set V) f x}:=by
  classical
  ext x
  constructor
  · intro hx
    change α < lineMax S f x at hx
    unfold lineMax at hx
    obtain ⟨u,hu⟩:=lt_iSup_iff.mp hx
    obtain ⟨t,ht⟩:=lt_iSup_iff.mp hu
    let W:Finset S:={u}
    have hu:u.val∈finiteAxes W:=Finset.mem_map.mpr ⟨u,Finset.mem_singleton_self _,rfl⟩
    exact mem_iUnion.mpr ⟨W,ht.trans_le (lineAverage_le _ f x hu t.property)⟩
  · rintro hx
    obtain ⟨W,hw⟩:=mem_iUnion.mp hx
    exact (show α<lineMax (↑(finiteAxes W):Set V) f x from hw).trans_le
      (lineMax_mono (finiteAxes_subset W) f x)

theorem tubeMax_level_finite (μ:Measure V) (S:Set V) (f:V→ℝ≥0∞) (α:ℝ≥0∞):
    {x|α<tubeMax μ S f x}=⋃ W:Finset S,{x|α<tubeMax μ (↑(finiteAxes W):Set V) f x}:=by
  classical
  ext x
  constructor
  · intro hx
    change α < tubeMax μ S f x at hx
    unfold tubeMax at hx
    obtain ⟨P,hP⟩:=lt_iSup_iff.mp hx
    obtain ⟨u,hu,b,hb,he⟩:=P.property.2.1
    let W:Finset S:={⟨u,hu⟩}
    have hU:u∈finiteAxes W:=Finset.mem_map.mpr ⟨⟨u,hu⟩,Finset.mem_singleton_self _,rfl⟩
    let Q:{P:ActualTube V // tubeProper P ∧ axisAllowed (↑(finiteAxes W):Set V) P.displacement ∧ x∈P.set 1}:=
      ⟨P.val,P.property.1,⟨u,hU,b,hb,he⟩,P.property.2.2⟩
    refine mem_iUnion.mpr ⟨W,hP.trans_le ?_⟩
    exact le_iSup (fun Q:{P:ActualTube V // tubeProper P ∧ axisAllowed (↑(finiteAxes W):Set V) P.displacement ∧ x∈P.set 1}=>
      tubeAverage μ f Q.val) Q
  · intro hx
    obtain ⟨W,hw⟩:=mem_iUnion.mp hx
    exact (show α<tubeMax μ (↑(finiteAxes W):Set V) f x from hw).trans_le
      (tubeMax_mono μ (finiteAxes_subset W) f x)

/-- Continuity from below of the actual outer measure gives the full
countable directional maximal distribution bound, including arbitrary
Lebesgue-measurable indicators via NullMeasurableSet. -/
theorem actual_countable_weak_line (μ:Measure V) {S:Set V} (hS:S.Countable)
    {p C:ℝ} (hw:UniformWeakLine μ S p C):WeakIndicator (lineMax S) μ p C:=by
  classical
  letI : Countable S:=hS
  intro E hE hEp hEf α hα
  let U:Finset S→Set V:=fun W=>{x|ENNReal.ofReal α<lineMax (↑(finiteAxes W):Set V) (ind E) x}
  have hdir:Directed (·⊆·) U:=by
    intro W Z
    exact ⟨W∪Z,fun _ hx=>hx.trans_le (lineMax_mono (finiteAxes_mono Finset.subset_union_left) _ _),
      fun _ hx=>hx.trans_le (lineMax_mono (finiteAxes_mono Finset.subset_union_right) _ _)⟩
  unfold distribution
  rw [lineMax_level_finite,hdir.measure_iUnion]
  exact iSup_le (fun W=>hw (finiteAxes W) (finiteAxes_subset W) E hE hEp hEf α hα)

theorem actual_countable_weak_tube (μ:Measure V) {S:Set V} (hS:S.Countable)
    {p C:ℝ} (hw:UniformWeakTube μ S p C):WeakIndicator (tubeMax μ S) μ p C:=by
  classical
  letI : Countable S:=hS
  intro E hE hEp hEf α hα
  let U:Finset S→Set V:=fun W=>{x|ENNReal.ofReal α<tubeMax μ (↑(finiteAxes W):Set V) (ind E) x}
  have hdir:Directed (·⊆·) U:=by
    intro W Z
    exact ⟨W∪Z,fun _ hx=>hx.trans_le (tubeMax_mono μ (finiteAxes_mono Finset.subset_union_left) _ _),
      fun _ hx=>hx.trans_le (tubeMax_mono μ (finiteAxes_mono Finset.subset_union_right) _ _)⟩
  unfold distribution
  rw [tubeMax_level_finite,hdir.measure_iUnion]
  exact iSup_le (fun W=>hw (finiteAxes W) (finiteAxes_subset W) E hE hEp hEf α hα)

/-- Full measurable-union part of Corollary 5.1: any countable axis
family with one uniform restricted weak estimate has bounded gain,
even for uncountably many tubes. -/
theorem actual_countable_union_weak_gain (μ:Measure V) [μ.IsAddHaarMeasure]
    {S:Set V} (hS:S.Countable) (T:Set (ActualTube V)) {A p C:ℝ}
    (hA:1≤A) (hp:1≤p) (hC:0≤C)
    (hT:∀ P∈T,tubeProper P ∧ axisAllowed S P.displacement)
    (hE:NullMeasurableSet (allTubeUnion T 1) μ) (hEp:0<μ (allTubeUnion T 1))
    (hEf:μ (allTubeUnion T 1)≠⊤)
    (hw:UniformWeakLine μ S p C∨UniformWeakTube μ S p C):
    μ (allTubeUnion T A)≠⊤ ∧
    μ.real (allTubeUnion T A)/μ.real (allTubeUnion T 1)≤((A+2)*C)^p:=
  actual_weak_gain_bound μ S T hA hp hC hT hE hEp hEf
    (hw.imp (actual_countable_weak_line μ hS) (actual_countable_weak_tube μ hS))

end
end Directional
