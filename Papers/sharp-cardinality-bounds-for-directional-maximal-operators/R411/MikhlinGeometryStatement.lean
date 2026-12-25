import R411.MikhlinBoundedLeaves
import R411.MikhlinFullLower
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2800000

/-- All explicit geometric, and only geometric, data needed from the
synchronous partition tree and bounded-complexity simplex triangulation.
No operator inequality, Fourier multiplier estimate, or target conclusion
is an input field. Its existence is NOT claimed by this definition. -/
structure ActualMikhlinTreeData (d b bcap S B : ℕ) (Ccross q : ℝ) (Q : Type) [Fintype Q]
    (y : Q→DVec d) where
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
  z : ∀ j,I (j+1)→Fin S→Fin (d+1)→DVec d
  hz : ∀ j i s,AffineIndependent ℝ (z j i s)
  hVert : ∀ j i s,leaf (j+1) i=false→∀ l,z j i s l∈closure (interior (C (j+1) i))
  tri : Q→ℕ→Fin S
  lam : Q→ℕ→Fin (d+1)→ℝ
  hlam : ∀ a j i,0≤lam a j i
  hsum : ∀ a j,∑ i,lam a j i=1
  hy : ∀ a j,leaf (j+1) (path a (j+1))=false→y a=∑ i,lam a j i • z j (path a (j+1)) (tri a j) i
  L : ℕ→ℕ
  hcross : letI := instI; ∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j
  hbranch : letI := instI; ∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤bcap
  hL : ∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))
  hCard : ∀ j≤J,∀ i : I (j+1),leaf (j+1) i=false→(Fintype.card {a : Q //path a (j+1)=i}:ℝ)≤2*q/(b:ℝ)^j
  hLeafCard : ∀ j≤J,∀ i : I (j+1),leaf (j+1) i=true→Fintype.card {a : Q //path a (j+1)=i}≤B

/-- Explicit geometric theorem still required: for fixed d, the tree and
simplex parameters are uniform, and valid configurations approximate every
point of the normalized [-1,1] chart. This is a precisely typed receiver
for the geometric existence+density part of the paper, NOT a proof of that
external result. All constraints concern finite labelled points, affine
simplices, crossing counts, path structure and cardinality only. -/
def ActualMikhlinGeometricDensity (d : ℕ) : Prop :=
  ∃ (b bcap S B : ℕ) (Ccross : ℝ),2≤b ∧ 0<bcap ∧ 0<S ∧ 0<Ccross ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ y : Q→DVec d,(∀ a j,|y a j|≤1)→
      y∈closure {z : Q→DVec d|Nonempty (ActualMikhlinTreeData d b bcap S B Ccross q Q z)}

theorem actualMikhlinChartUpper_of_geometry_Honzik {d : ℕ} (hd : 2≤d)
    (hGeo : ActualMikhlinGeometricDensity d) (hHon : ActualHonzikLocalBound (d+1)) :
    ActualMikhlinChartUpper d := by
  obtain ⟨b,bcap,S,B,Ccross,hb,hcap,hS,hC,hGeo'⟩ := hGeo
  obtain ⟨G,hG,hT⟩ := actualMikhlin_chart_bounded_leaves_from_geometry_Honzik (B:=B) hd hb hcap hS hC hHon
  apply actualMikhlinChartUpper_of_dense d G hG
  intro Q instQ q hq hc
  refine ⟨{z : Q→DVec d|Nonempty (ActualMikhlinTreeData d b bcap S B Ccross q Q z)},hGeo' q hq hc,?_⟩
  intro y hy A m hm u
  have D := Classical.choice hy
  letI := D.instI
  rcases isEmpty_or_nonempty Q with h|h
  · haveI := h
    simp [actualOutputLp]
  have hA : 0≤A := (actualMikhlinSymbol A (m (Classical.choice h)) (hm (Classical.choice h))
        (actualChartDirection (y (Classical.choice h)))).C_nonneg
  exact hT q D.J hq D.hJ y D.C D.leaf D.par D.path D.hpath D.hEnd
    D.z D.hz D.hVert D.tri D.lam D.hlam D.hsum D.hy D.L D.hcross D.hbranch D.hL D.hCard D.hLeafCard A hA m hm u

/-- Exact original Theorem 1.2, conditional on the two explicitly named
external inputs. All label, dimension, cardinality, symbols and L²-input
quantifiers are exactly those of PaperMikhlinTheorem. The lower branch
is proved unconditionally; no hypothesis reproduces the upper theorem. -/
theorem paper_mikhlin_from_geometry_Honzik
    (hGeo : ∀ d : ℕ,2≤d→ActualMikhlinGeometricDensity d)
    (hHon : ∀ d : ℕ,2≤d→ActualHonzikLocalBound (d+1)) : PaperMikhlinTheorem :=
  ⟨actualMikhlin_global_upper_from_chart (fun d hd=>actualMikhlinChartUpper_of_geometry_Honzik hd (hGeo d hd) (hHon d hd)),
    paper_mikhlin_lower⟩

end
end R411
