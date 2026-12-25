import R411.GeometrySimplexCover
import R411.GeometryGenericReceiver
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Pure finite tree data. There is no analytic estimate or simplex
triangulation field. Nonterminal cells have enough assigned generic
points to ensure nonempty interior. -/
structure ActualChanRawTree (d b bcap B F : ℕ) (Ccross q : ℝ)
    (Q : Type) [Fintype Q] (y : Q→DVec d) where
  J : ℕ
  hJ : (b:ℝ)^J≤q
  I : ℕ→Type
  instI : ∀ j,Fintype (I j)
  C : ∀ j,I j→Set (DVec d)
  leaf : ∀ j,I j→Bool
  par : ∀ j,I (j+1)→I j
  path : Q→∀ j,I j
  hpath : ∀ a j,par j (path a (j+1))=path a j
  hEnd : ∀ a,leaf (J+1) (path a (J+1))=true
  L : ℕ→ℕ
  hcross : letI := instI; ∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j
  hbranch : letI := instI; ∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤bcap
  hL : ∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))
  hCard : ∀ j≤J,∀ i : I (j+1),leaf (j+1) i=false→(Fintype.card {a : Q //path a (j+1)=i}:ℝ)≤2*q/(b:ℝ)^j
  hLeafCard : ∀ j≤J,∀ i : I (j+1),leaf (j+1) i=true→Fintype.card {a : Q //path a (j+1)=i}≤B
  A : ∀ j,I (j+1)→Fin F→DVec d
  c : ∀ j,I (j+1)→Fin F→ℝ
  hA : ∀ j i l,A j i l≠0
  hC : ∀ j i,leaf (j+1) i=false→C (j+1) i=geometryPolytope (A j i) (c j i)
  hbounded : ∀ j i,leaf (j+1) i=false→∃ R : ℝ,∀ x∈C (j+1) i,‖x‖≤R
  hMem : ∀ a j,leaf (j+1) (path a (j+1))=false→y a∈C (j+1) (path a (j+1))
  hNonleafCard : ∀ j i,leaf (j+1) i=false→d+1≤Fintype.card {a : Q //path a (j+1)=i}

lemma geometryChanRaw_interior {d b bcap B F : ℕ} {Ccross q : ℝ} {Q : Type} [Fintype Q]
    {y : Q→DVec d} (hy : geometryGeneralPosition y)
    (T : ActualChanRawTree d b bcap B F Ccross q Q y)
    (j : ℕ) (i : T.I (j+1)) (hl : T.leaf (j+1) i=false) :
    (interior (T.C (j+1) i)).Nonempty := by
  let Q' := {a : Q //T.path a (j+1)=i}
  have hc : Fintype.card (Fin (d+1))≤Fintype.card Q' := by simpa [Q'] using T.hNonleafCard j i hl
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Fin (d+1) ↪ Q := e.trans (Function.Embedding.subtype _)
  have hInd := hy _ le_rfl f
  have hSpan : affineSpan ℝ (range (y ∘ f))=⊤ :=
    hInd.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [finrank_euclideanSpace_fin])
  have hSubset : range (y ∘ f)⊆T.C (j+1) i := by
    rintro x ⟨l,rfl⟩
    have H := T.hMem (f l) j (by change T.leaf (j+1) (T.path (e l).val (j+1))=false; rw [(e l).property]; exact hl)
    change y (e l).val∈T.C (j+1) i
    change y (e l).val∈T.C (j+1) (T.path (e l).val (j+1)) at H
    simpa only [(e l).property] using H
  have hConv : Convex ℝ (T.C (j+1) i) := by
    rw [T.hC j i hl]
    exact geometryPolytope_convex _ _
  exact (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hSpan).mono
    (interior_mono (convexHull_min hSubset hConv))

theorem geometryChanRaw_to_polyhedron {d b bcap B F : ℕ} {Ccross q : ℝ} {Q : Type}
    [Fintype Q] {y : Q→DVec d} (hy : geometryGeneralPosition y)
    (T : ActualChanRawTree d b bcap B F Ccross q Q y) :
    Nonempty (ActualPolyhedronTreeData d b bcap ((2^F)^(d+1)) B F Ccross q Q y) := by
  let S := (2^F)^(d+1)
  have hS : 0<S := by unfold S; positivity
  obtain ⟨base⟩ : Nonempty (AffineBasis (Fin (d+1)) ℝ (DVec d)) := by
    apply AffineBasis.exists_affineBasis_of_finiteDimensional
    simp [finrank_euclideanSpace_fin]
  have H (j : ℕ) (i : T.I (j+1)) :
      ∃ z : Fin S→Fin (d+1)→DVec d,
         (∀ s,AffineIndependent ℝ (z s)) ∧
         (T.leaf (j+1) i=false→∀ s l,z s l∈closure (interior (T.C (j+1) i))) ∧
         (T.leaf (j+1) i=false→∀ x∈T.C (j+1) i,∃ s,∃ lam : Fin (d+1)→ℝ,
           (∀ l,0≤lam l) ∧ ∑ l,lam l=1 ∧ x=∑ l,lam l•z s l) := by
    by_cases hl : T.leaf (j+1) i=false
    · have hInt := geometryChanRaw_interior hy T j i hl
      obtain ⟨R,hR⟩:=T.hbounded j i hl
      rw [T.hC j i hl] at hInt hR
      obtain ⟨z,hz,hV,hCover⟩ := geometryPolytope_simplexCover (T.A j i) (T.c j i) R hR hInt
      rw [T.hC j i hl]
      exact ⟨z,hz,fun _=>hV,fun _=>hCover⟩
    · exact ⟨fun _=>base,fun _=>base.ind,fun h=>False.elim (hl h),fun h=>False.elim (hl h)⟩
  choose z hz hV hCover using H
  have Hlam (a : Q) (j : ℕ) : ∃ s : Fin S,∃ lam : Fin (d+1)→ℝ,
      (∀ l,0≤lam l) ∧ ∑ l,lam l=1 ∧
      (T.leaf (j+1) (T.path a (j+1))=false→y a=∑ l,lam l•z j (T.path a (j+1)) s l) := by
    by_cases hl : T.leaf (j+1) (T.path a (j+1))=false
    · obtain ⟨s,lam,hL,hSum,hEq⟩:=hCover j (T.path a (j+1)) hl (y a) (T.hMem a j hl)
      exact ⟨s,lam,hL,hSum,fun _=>hEq⟩
    · exact ⟨⟨0,hS⟩,Pi.single 0 1,fun l=>by simp [Pi.single_apply]; split_ifs <;> norm_num,
       by simp,fun h=>False.elim (hl h)⟩
  choose tri lam hlam hsum hy' using Hlam
  let D : ActualMikhlinTreeData d b bcap S B Ccross q Q y := {
    J:=T.J
    hJ:=T.hJ
    I:=T.I
    instI:=T.instI
    C:=T.C
    leaf:=T.leaf
    par:=T.par
    path:=T.path
    hpath:=T.hpath
    hEnd:=T.hEnd
    z:=z
    hz:=hz
    hVert:=fun j i s h l=>hV j i h s l
    tri:=tri
    lam:=lam
    hlam:=hlam
    hsum:=hsum
    hy:=hy'
    L:=T.L
    hcross:=T.hcross
    hbranch:=T.hbranch
    hL:=T.hL
    hCard:=T.hCard
    hLeafCard:=T.hLeafCard
  }
  exact ⟨{D:=D,A:=T.A,c:=T.c,hA:=T.hA,hC:=T.hC}⟩

def ActualChanRawHierarchy (d : ℕ) : Prop :=
  ∃ (b bcap B F : ℕ) (Ccross : ℝ),2≤b ∧ 0<bcap ∧ 0<F ∧ 0<Ccross ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ y : Q→DVec d,(∀ a j,|y a j|≤2)→ geometryGeneralPosition y→
      Nonempty (ActualChanRawTree d b bcap B F Ccross q Q y)

theorem actualChanGenericPolyhedron_of_raw {d : ℕ} (h : ActualChanRawHierarchy d) :
    ActualChanGenericPolyhedronHierarchy d := by
  obtain ⟨b,bcap,B,F,Ccross,hb,hcap,hF,hC,hG⟩:=h
  refine ⟨b,bcap,(2^F)^(d+1),B,F,Ccross,hb,hcap,by positivity,hF,hC,?_⟩
  intro Q instQ q hq hc y hy hgen
  obtain ⟨T⟩ := hG q hq hc y hy hgen
  exact geometryChanRaw_to_polyhedron hgen T

theorem paper_R411_main_from_raw_Chan_hierarchy
    (h : ∀ d : ℕ,2≤d→ActualChanRawHierarchy d) :
    PaperR411MainTheorems :=
  paper_R411_main_from_generic_polyhedron_hierarchy (fun d hd=>actualChanGenericPolyhedron_of_raw (h d hd))

end
end R411
