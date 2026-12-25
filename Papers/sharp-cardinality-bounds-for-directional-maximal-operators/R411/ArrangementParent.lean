import R411.ArrangementCount
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {d N W : ℕ} (A:Fin N→DVec d)(b:Fin N→ℝ)(P:Fin W→DVec d)(e:Fin W→ℝ)

def combinedA:Fin (N+W)→DVec d:=Fin.addCases A P
def combinedC:Fin (N+W)→ℝ:=Fin.addCases b e

def wallSet (N W:ℕ):Finset (Fin (N+W)):=Finset.univ.map (Fin.natAddEmb N)

@[simp] lemma combinedA_sample (j:Fin N):combinedA A P (Fin.castAdd W j)=A j:=by simp [combinedA]
@[simp] lemma combinedC_sample (j:Fin N):combinedC b e (Fin.castAdd W j)=b j:=by simp [combinedC]
@[simp] lemma combinedA_wall (j:Fin W):combinedA A P (Fin.natAdd N j)=P j:=by simp [combinedA]
@[simp] lemma combinedC_wall (j:Fin W):combinedC b e (Fin.natAdd N j)=e j:=by simp [combinedC]

lemma wallSet_card:(wallSet N W).card=W:=by simp [wallSet]
lemma wallSet_mem (j:Fin (N+W)):j∈wallSet N W↔N≤j.val:=by
  constructor
  · intro h;obtain ⟨k,_,rfl⟩:=Finset.mem_map.mp h;change N≤N+k.val;omega
  · intro h
    let k:Fin W:=⟨j.val-N,by omega⟩
    refine Finset.mem_map.mpr ⟨k,Finset.mem_univ _,?_⟩
    apply Fin.ext;change N+(j.val-N)=j.val;omega

lemma combined_wall_nonzero (hp:∀ j,P j≠0):∀ j∈wallSet N W,combinedA A P j≠0:=by
  intro j hj;obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hj
  change combinedA A P (Fin.natAdd N i)≠0
  simpa using hp i

lemma parent_scope (x:DVec d)(hx:x∈geometryPolytope P e):
    closedFace (combinedA A P) (combinedC b e) (signVector (combinedA A P) (combinedC b e) x)⊆geometryPolytope P e:=by
  intro y hy j
  have W:=hy (Fin.natAdd N j)
  simp only [signVector,value,combinedA_wall,combinedC_wall] at W
  have X:=hx j
  rcases eq_or_lt_of_le X with h|h
  · rw [sign_none.mpr h.symm] at W
    exact W.ge
  · rw [sign_pos.mpr h] at W
    exact W

lemma parent_interior_test (x:DVec d)(hx:x∈geometryPolytope P e)
    (hn:∀ j∈wallSet N W,value (combinedA A P) (combinedC b e) j x≠0):
    x∈interior (geometryPolytope P e):=by
  apply geometryPolytope_strict_interior
  intro i
  have J:=hn (Fin.natAdd N i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  simp only [value,combinedA_wall,combinedC_wall] at J
  exact lt_of_le_of_ne (hx i) J.symm

/-- Reindex a no-wall tuple into the independently labeled sample.
The equality of actual affine systems preserves the *unique-point*
indicator, not just a cardinal bound on tuples. -/
theorem interiorTuple_sample_count :
    ((interiorTuples (combinedA A P) (combinedC b e) (geometryPolytope P e) (wallSet N W)).card:ℝ)
      ≤ chanSampleVertexWeight A b (geometryPolytope P e) (id:Fin N→Fin N):=by
  let G:=interiorTuples (combinedA A P) (combinedC b e) (geometryPolytope P e) (wallSet N W)
  let target:Finset (Fin d↪Fin N):=Finset.univ.filter (fun g=>∃ x∈interior (geometryPolytope P e),chanVertexPoint A b (g:Fin d→Fin N)=some x)
  have scope (g:G)(i:Fin d): (g.val i).val<N := by
    have H:=(Finset.mem_filter.mp g.property).2.1 i
    exact lt_of_not_ge (fun h=>H ((wallSet_mem _).2 h))
  let lift (g:G):Fin d↪Fin N:=⟨fun i=>(g.val i).castLT (scope g i),fun i j he=>g.val.injective (Fin.ext (congrArg (fun k:Fin N=>k.val) he))⟩
  have HL (g:G)(i:Fin d):Fin.castAdd W (lift g i)=g.val i:=Fin.ext rfl
  have point (g:G):chanVertexPoint A b (lift g)=chanVertexPoint (combinedA A P) (combinedC b e) (g.val:Fin d→Fin (N+W)):=by
    have hc (i:Fin d):combinedC b e (g.val i)=b (lift g i):=by rw [←HL];simp
    have ha (i:Fin d):combinedA A P (g.val i)=A (lift g i):=by rw [←HL];simp
    unfold chanVertexPoint
    simp_rw [hc,ha]
  have M (g:G): lift g∈target:=by
    apply Finset.mem_filter.mpr
    obtain ⟨x,hx,he⟩:=(Finset.mem_filter.mp g.property).2.2
    exact ⟨Finset.mem_univ _,x,hx,(point g).trans he⟩
  let f (g:G):target:=⟨lift g,M g⟩
  have injective:Function.Injective f:=by
    intro g h eq
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    have E:lift g i=lift h i:=congrArg (fun t:target=>t.val i) eq
    exact (HL g i).symm.trans ((congrArg (Fin.castAdd W) E).trans (HL h i))
  have count:=Fintype.card_le_of_injective f injective
  simp only [Fintype.card_coe] at count
  unfold chanSampleVertexWeight chanVertexIndicator
  have H:(∑ g : Fin d↪Fin N,if ∃ x∈interior (geometryPolytope P e),chanVertexPoint A b (g:Fin d→Fin N)=some x then (1:ℝ) else 0)=target.card:=
    Finset.sum_boole _ _
  have L:(G.card:ℝ)≤target.card:=by exact_mod_cast count
  simpa only [Function.id_comp,H] using L
end
end R411.Arrangement
