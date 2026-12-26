import R339.ActualBadLimsup
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section

/-- Actual finite-scale all-hyperplane spread-out condition, expressed
on the original finite direction cubes and all singular dyadic scales
through j=B*N. The chosen sup-norm neighborhood is contained in the
Euclidean neighborhood tested in CSWZ, so this is a sufficient
(stronger) hypothesis once one translates normalized normals. -/
def DiscreteSpread {D:ℕ}(B N:ℕ)(F:Finset (Fin D→ℕ))(β C:ℝ):Prop:=
    ∀T⊆F,∀ℓ:ℕ,(∀x∈cellUnion (2^B) N T,ℓ≤(singularScales (cellUnion (2^B) N T) x (B*N) β).card)→
      (T.card:ℝ)/(F.card:ℝ)≤ C*(2:ℝ)^(-β*(ℓ:ℝ))

def DiscreteFrostman {d:ℕ}(P:Finset (Param d))(δ t C:ℝ):Prop:=
    ∀x:Param d,∀r:ℝ,δ≤r→
      ((P.filter fun y=>y∈ball x r).card:ℝ)≤ C*r^t*(P.card:ℝ)

def Separated {d:ℕ}(P:Finset (Param d))(δ:ℝ):Prop:=
    ∀x∈P,∀y∈P,x≠y→δ≤ dist x y

/-- Exact external finite projection receiver needed by this manuscript.
This is a named PROPOSITION, not an axiom or a proved theorem. It is
the coordinate-chart version of Cohen–Shmerkin–Wang–Zakharov,
arXiv:2610.13682v1, Definition 1.5/Theorem 1.7 after lattice/metric
normalization and harmless covering constants. It is intentionally
left as an explicit premise of the receiver until the deep external
proof itself has been formalized. This statement does NOT assume the
paper's projection-law conclusion. -/
def CSWZDiscreteInput (B k m:ℕ):Prop:=
  ∀ β t η:ℝ,0<β→0<t→t<k→0<η→
    ∃ ε c:ℝ,∃J:ℕ,0<ε∧0<c∧
      ∀ N≥J,∀F:Finset (Fin (k*m)→ℕ),
        F.Nonempty→(cellUnion (2^B) N F⊆unitCube (k*m))→
        DiscreteSpread B N F β ((baseScale B N)^(-ε))→
        ∀P:Finset (Param (k+m)),P.Nonempty→
          (∀p∈P,p∈unitCube (k+m))→Separated P (baseScale B N)→
          DiscreteFrostman P (baseScale B N) t ((baseScale B N)^(-ε))→
          ∃g∈F,∀θ∈baseCell (2^B) N g,∀Q⊆P,
            (baseScale B N)^ε*(P.card:ℝ)≤ Q.card→
            c*(baseScale B N)^(η-t)≤(projectionCoverCount (baseScale B N) (Q.image (coordinateProjection θ)):ℝ)
end
end R339.Actual
