import R411.GeometryFacetConstruction
import R411.SmoothGeometryAndInduction
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma geometryPolytope_convex {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) :
    Convex ℝ (geometryPolytope a c) := by
  rw [convex_iff_add_mem]
  intro x hx y hy u v hu hv huv l
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have H1 := mul_nonneg hu (hx l)
  have H2 := mul_nonneg hv (hy l)
  have H3 := congrArg (fun t : ℝ=>t*c l) huv
  dsimp at H3
  nlinarith

/-- The sole remaining tree geometry can be supplied by genuine convex
polyhedra, with an independently bounded number of children and fixed
facet counts, and finite simplex triangulations. All facet normal and
nearest-affine-plane comparisons are constructed rather than hypothesized. -/
structure ActualPolyhedronTreeData (d b bcap S B F : ℕ) (Ccross q : ℝ)
    (Q : Type) [Fintype Q] (y : Q→DVec d) where
  D : ActualMikhlinTreeData d b bcap S B Ccross q Q y
  A : ∀ j,D.I (j+1)→Fin F→DVec d
  c : ∀ j,D.I (j+1)→Fin F→ℝ
  hA : ∀ j i l,A j i l≠0
  hC : ∀ j i,D.leaf (j+1) i=false→D.C (j+1) i=geometryPolytope (A j i) (c j i)

theorem actualSmoothTree_of_polyhedron {d b bcap S B F : ℕ} {Ccross q : ℝ}
    {Q : Type} [Fintype Q] {y : Q→DVec d} (hS : 0<S) (hF : 0<F)
    (P : ActualPolyhedronTreeData d b bcap S B F Ccross q Q y) :
    Nonempty (ActualSmoothTreeGeometry d b bcap S B F Ccross q Q y) := by
  let D := P.D
  have hy (a : Q) (j : ℕ) (hl : D.leaf (j+1) (D.path a (j+1))=false) :
      y a∈closure (interior (D.C (j+1) (D.path a (j+1)))) := by
    let i := D.path a (j+1)
    have hConv : Convex ℝ (D.C (j+1) i) := by
      rw [P.hC j i hl]
      exact geometryPolytope_convex _ _
    rw [D.hy a j hl]
    exact hConv.interior.closure.sum_mem (fun l _=>D.hlam a j l) (D.hsum a j)
      (fun l _=>D.hVert j i (D.tri a j) hl l)
  have hGeom (a : Q) (j : ℕ) :
      ∃ s : ℝ,∃ z : DVec d,0≤s ∧ ‖y a-z‖=s ∧
        (D.leaf (j+1) (D.path a (j+1))=false→Metric.ball (y a) s⊆interior (D.C (j+1) (D.path a (j+1)))) ∧
        (D.leaf (j+1) (D.path a (j+1))=false→∃ l : Fin F,
           inner ℝ (geometryFacetNormal (P.A j (D.path a (j+1)) l) (P.c j (D.path a (j+1)) l))
             (actualChartDirection z)=0) := by
    let i := D.path a (j+1)
    by_cases hl : D.leaf (j+1) i=false
    · have hC : D.C (j+1) i=geometryPolytope (P.A j i) (P.c j i) := P.hC j i hl
      have hY := hy a j hl
      change y a∈closure (interior (D.C (j+1) i)) at hY
      rw [hC] at hY
      have hY' : y a∈geometryPolytope (P.A j i) (P.c j i) :=
        (closure_minimal interior_subset (geometryPolytope_closed _ _)) hY
      obtain ⟨s,z,hs,hz,hB,hF'⟩ := geometryPolytope_facet hF (P.A j i) (P.hA j i) (P.c j i) (y a) hY'
      exact ⟨s,z,hs,hz,fun _=>by change Metric.ball (y a) s⊆interior (D.C (j+1) i); rw [hC]; exact hB,fun _=>hF'⟩
    · exact ⟨0,y a,le_rfl,by simp,fun h=>False.elim (hl h),fun h=>False.elim (hl h)⟩
  choose s z hS0 hDist hBall hFacet using hGeom
  let δ (a : Q) (j : ℕ) := min 1 (s a j)
  let w (j : ℕ) (i : D.I (j+1)) := D.z j i ⟨0,hS⟩ 0
  let normal (j : ℕ) (i : D.I (j+1)) (l : Fin F) :=
    geometryFacetNormal (P.A j i l) (P.c j i l)
  refine ⟨{
    D:=D
    δ:=δ
    s:=s
    w:=w
    z:=z
    normal:=normal
    hδ0:=fun a j=>le_min (by norm_num) (hS0 a j)
    hδ1:=fun a j=>min_le_left _ _
    hδs:=fun a j=>min_le_right _ _
    hball:=hBall
    hy:=hy
    hw:=fun j i h=>D.hVert j i ⟨0,hS⟩ h 0
    hdist:=fun a j=>by rw [hDist a j]
    hnormal:=fun j i l=>geometryFacetNormal_ne_zero (P.hA j i l) _
    hfacet:=hFacet }⟩

def ActualPolyhedronGeometricDensity (d : ℕ) : Prop :=
  ∃ (b bcap S B F : ℕ) (Ccross : ℝ),2≤b ∧ 0<bcap ∧ 0<S ∧ 0<F ∧ 0<Ccross ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ y : Q→DVec d,(∀ a j,|y a j|≤1)→
      y∈closure {z : Q→DVec d|(∀ a j,|z a j|≤2) ∧
        Nonempty (ActualPolyhedronTreeData d b bcap S B F Ccross q Q z)}

theorem actualSmoothGeometricDensity_of_polyhedron {d : ℕ}
    (h : ActualPolyhedronGeometricDensity d) : ActualSmoothGeometricDensity d := by
  obtain ⟨b,bcap,S,B,F,Ccross,hb,hcap,hS,hF,hC,hG⟩:=h
  refine ⟨b,bcap,S,B,F,Ccross,hb,hcap,hC,?_⟩
  intro Q instQ q hq hc y hy
  apply closure_mono _ (hG q hq hc y hy)
  rintro z ⟨hz,⟨P⟩⟩
  exact ⟨hz,actualSmoothTree_of_polyhedron hS hF P⟩
end
end R411
