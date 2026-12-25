import R411.GeometryGeneralPosition
import R411.GeometryPolyhedronReceiver
import R411.HonzikPaperAssembly
namespace R411
open Set
noncomputable section
set_option maxHeartbeats 1200000

/-- The remaining geometric problem is the existence of the actual
Chan hierarchy only on finite generic points. Generic density, facet
comparison, Fourier estimates and analytic assembly are all internal. -/
def ActualChanGenericPolyhedronHierarchy (d : ℕ) : Prop :=
  ∃ (b bcap S B F : ℕ) (Ccross : ℝ),2≤b ∧ 0<bcap ∧ 0<S ∧ 0<F ∧ 0<Ccross ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ y : Q→DVec d,(∀ a j,|y a j|≤2)→ geometryGeneralPosition y→
      Nonempty (ActualPolyhedronTreeData d b bcap S B F Ccross q Q y)

theorem actualPolyhedronGeometricDensity_of_generic {d : ℕ}
    (h : ActualChanGenericPolyhedronHierarchy d) : ActualPolyhedronGeometricDensity d := by
  obtain ⟨b,bcap,S,B,F,Ccross,hb,hcap,hS,hF,hC,hG⟩:=h
  refine ⟨b,bcap,S,B,F,Ccross,hb,hcap,hS,hF,hC,?_⟩
  intro Q instQ q hq hc y hy
  apply closure_mono _ (geometryGeneralPosition_dense_box y hy)
  rintro z ⟨hz,hgen⟩
  exact ⟨hz,hG q hq hc z hz hgen⟩

/-- The exact three paper conclusions, with ONLY a purely finite convex
geometric hierarchy assertion on generic directions remaining. The
uniform branching cap is independent of the synchronous scale b. -/
theorem paper_R411_main_from_generic_polyhedron_hierarchy
    (h : ∀ d : ℕ,2≤d→ActualChanGenericPolyhedronHierarchy d) :
    PaperR411MainTheorems :=
  paper_R411_main_from_one_ingredient (fun d hd=>
    actualSmoothGeometricDensity_of_polyhedron (actualPolyhedronGeometricDensity_of_generic (h d hd)))

end
end R411
