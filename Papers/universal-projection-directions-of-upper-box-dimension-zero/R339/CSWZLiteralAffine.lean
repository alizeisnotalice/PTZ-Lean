import R339.CSWZReflectionGeometry
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- The original affine Grassmannian slope/intercept chart, in the
coordinate order (target,source). The source m coordinates are free;
this is the same graph chart as CSWZ with matrix transposition and
coordinate permutation. -/
def affineGraphPoint {k m:ℕ}(θ:Param (k*m))(b:Param k)(y:Param m):Param (k+m):=
  Fin.addCases (fun i=>b i+∑j:Fin m,paramEntry θ i j*y j) y
def affineGraph {k m:ℕ}(θ:Param (k*m))(b:Param k):Set (Param (k+m)):=Set.range (affineGraphPoint θ b)
lemma graphOffset_affineGraphPoint {k m:ℕ}(θ:Param (k*m))(b:Param k)(y:Param m):
    graphOffset θ (affineGraphPoint θ b y)=b:=by
  funext i
  simp [graphOffset,affineGraphPoint]
lemma affineGraph_eq_fiber {k m:ℕ}(θ:Param (k*m))(b:Param k):
    affineGraph θ b={x|graphOffset θ x=b}:=by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact graphOffset_affineGraphPoint θ b y
  · intro hx
    have H:=congrFun hx
    refine ⟨fun j=>x (Fin.natAdd k j),?_⟩
    funext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simp only [affineGraphPoint,Fin.addCases_left]
      have Hj:=H j
      unfold graphOffset at Hj
      linarith
    · simp [affineGraphPoint]
lemma affineGraphPoint_injective {k m:ℕ}(θ:Param (k*m))(b:Param k):Function.Injective (affineGraphPoint θ b):=by
  intro y z h
  funext j
  simpa [affineGraphPoint] using congrFun h (Fin.natAdd k j)
lemma affineGraph_chart_injective {k m:ℕ}:
    Function.Injective (fun p:Param (k*m)×Param k=>affineGraph p.1 p.2):=by
  rintro ⟨θ,b⟩ ⟨φ,c⟩ h
  change affineGraph θ b=affineGraph φ c at h
  have hPoint:∀y:Param m,graphOffset φ (affineGraphPoint θ b y)=c:=by
    intro y
    have H:affineGraphPoint θ b y∈affineGraph φ c:=h ▸ mem_range_self y
    rwa [affineGraph_eq_fiber] at H
  have hb:b=c:=by
    have H:=hPoint 0
    funext i
    simpa [graphOffset,affineGraphPoint] using congrFun H i
  have hθ:θ=φ:=by
    funext l
    let ij:=finProdFinEquiv.symm l
    let i:Fin k:=ij.1
    let j:Fin m:=ij.2
    let y:Param m:=fun j'=>if j'=j then 1 else 0
    have H:=congrFun (hPoint y) i
    simp only [graphOffset,affineGraphPoint,Fin.addCases_left,Fin.addCases_right] at H
    have hSum:∀ψ:Param (k*m),(∑j':Fin m,paramEntry ψ i j'*y j')=paramEntry ψ i j:=by
      intro ψ
      simp [y,Finset.sum_ite_eq']
    rw [hSum,hSum,hb] at H
    have he:paramEntry θ i j=paramEntry φ i j:=by linarith
    have hi:finProdFinEquiv (i,j)=l:=by change finProdFinEquiv (finProdFinEquiv.symm l)=l;exact Equiv.apply_symm_apply _ _
    simpa only [paramEntry,hi] using he
  exact Prod.ext hθ hb

-- The dyadic cells of the actual graph configuration in the product
-- slope/intercept chart. g uniquely encodes the slope cell.
def affineCellCount {B N k m:ℕ}(F:Finset (Fin (k*m)→ℕ))(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)):Finset ((Fin (k*m)→ℕ)×Lattice k):=
  F.biUnion fun g=>(((P.filter fun p=>g∈S p).image (graphOffset (directionCenter B N g))).image (gridIndex (baseScale B N))).image (fun v=>(g,v))
theorem affineCellCount_exact {B N k m:ℕ}(F:Finset (Fin (k*m)→ℕ))(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)):
    (affineCellCount (B:=B) (N:=N) F P S).card=
      ∑g∈F,projectionCoverCount (baseScale B N) ((P.filter fun p=>g∈S p).image (graphOffset (directionCenter B N g))):=by
  unfold affineCellCount
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro g _
    exact Finset.card_image_of_injective _ (Prod.mk_right_injective g)
  · intro g hg h hh hne
    unfold Function.onFun

    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst he).symm

/-- The exact affine plane cardinality statement of CSWZ II Theorem
1.6 in a reordered slope chart, restricted to nonnegative slope
cubes and exactly M incidences per point. This is the next actual
external obligation, not a proved result here. -/
def LiteralAffineFurstenbergInput (B k m:ℕ):Prop:=
    ∀s t η:ℝ,0<s→s≤1→0<t→t≤k→0<η→∃ε:ℝ,∃J:ℕ,0<ε∧
    ∀N≥J,∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,p∈unitCube (k+m))→GridPoints (baseScale B N) P→
    LiteralGridFrostman (baseScale B N) t ((baseScale B N)^(-ε)) (B*N) P→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Fin (k*m)→ℕ),
    (∀p∈P,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s ((baseScale B N)^(-ε)))→
    (baseScale B N)^(η-t)*(M:ℝ)≤(affineCellCount (B:=B) (N:=N) F P S).card
end
end R339.CSWZ
