import R339.CSWZFurstAlmostCover
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 2000000
def StrictGridDirection {d:ℕ}(j:ℕ)(g:Lattice d):Prop:=
  ∀i,0≤gridCenter (dyScale j) g i∧gridCenter (dyScale j) g i<1

lemma strictGridDirection_unit {d j:ℕ}{g:Lattice d}(h:StrictGridDirection j g):
    gridCenter (dyScale j) g∈unitCube d:=fun i=>⟨(h i).1,(h i).2.le⟩

lemma strictGridDirection_parent {d j n:ℕ}(g:Lattice d)(h:StrictGridDirection j g):
    StrictGridDirection n (directionParent j n g):=by
  have H:∀i,0≤gridCenter (dyScale j) g i∧gridCenter (dyScale j) g i<1:=h
  intro i
  have hG:gridCenter (dyScale n) (directionParent j n g) i≤gridCenter (dyScale j) g i:=
    ((gridCell_iff (dyScale_pos n) _ _).mpr rfl i).1
  exact ⟨(snap_unit (dyScale_pos n) (strictGridDirection_unit h) i).1,hG.trans_lt (H i).2⟩

end
end R339.CSWZ
