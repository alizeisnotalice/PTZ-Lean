import R411.CapacityArrangement
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1200000

/-- Padding a finite nonempty list of constraints by repeating its first
facet keeps the actual polyhedron, and all normals stay nonzero. -/
def padIndex {W F:ℕ}(hW:0<W)(i:Fin F):Fin W:=
  if h:i.val<W then i.castLT h else ⟨0,hW⟩

lemma padIndex_surjective {W F:ℕ}(hW:0<W)(hWF:W≤F):Function.Surjective (@padIndex W F hW):=by
  intro j
  refine ⟨Fin.castLE hWF j,?_⟩
  unfold padIndex
  have H:(Fin.castLE hWF j).val<W:=j.isLt
  rw [dif_pos H]
  rfl

theorem pad_polytope {d W F:ℕ}(hW:0<W)(hWF:W≤F)
    (a:Fin W→DVec d)(c:Fin W→ℝ):
    geometryPolytope (a∘padIndex (F:=F) hW) (c∘padIndex (F:=F) hW)=geometryPolytope a c:=by
  ext x
  change (∀ i:Fin F,0≤c (padIndex hW i)+inner ℝ (a (padIndex hW i)) x)↔_
  constructor
  · intro H j
    obtain ⟨i,rfl⟩:=padIndex_surjective hW hWF j
    exact H i
  · intro H i
    exact H (padIndex hW i)

end
end R411.Capacity
