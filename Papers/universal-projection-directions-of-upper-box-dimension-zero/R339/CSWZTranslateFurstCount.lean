import R339.CSWZTranslateNormalize
import R339.CSWZCriticalExponent
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma graphOffset_add {k m:ℕ}(θ:Param (k*m))(x y:Param (k+m)):
    graphOffset θ (x+y)=graphOffset θ x+graphOffset θ y:=by
  funext i
  simp only [graphOffset,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring
lemma graphOffset_sub {k m:ℕ}(θ:Param (k*m))(x y:Param (k+m)):
    graphOffset θ (x-y)=graphOffset θ x-graphOffset θ y:=by
  funext i
  simp only [graphOffset,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring
lemma projectionCoverCount_union {d:ℕ}{I:Type*}(δ:ℝ)(T:Finset I)(P:I→Finset (Param d)):
    projectionCoverCount δ (T.biUnion P)≤∑i∈T,projectionCoverCount δ (P i):=by
  unfold projectionCoverCount
  have he:(T.biUnion P).image (gridIndex δ)=T.biUnion (fun i=>(P i).image (gridIndex δ)):=by
    ext v;simp only [Finset.mem_image,Finset.mem_biUnion];aesop
  rw [he]
  exact Finset.card_biUnion_le
lemma projectionCoverCount_translation {d:ℕ}{δ:ℝ}(hδ:0<δ)(a:Param d)(P:Finset (Param d)):
    projectionCoverCount δ (P.image (fun p=>p+a))≤projectionCoverCount δ P*5^d:=
  coverCount_isometry hδ _ (fun _ _=>dist_add_right _ _ _) P

/-- Actual affine incidence-cover budget for choosing a representative
of each retained translated point. No uniqueness of original
representations needed; the translation number and source point are
explicit functions on the normalized finite point family. -/
theorem translated_affine_count_bound {B N k m R:ℕ}
    (F:Finset (Fin (k*m)→ℕ))(P Q:Finset (Param (k+m)))
    (ω:Fin R→ShiftGrid (k+m) (B*N))(u:Lattice (k+m))
    (p0:Param (k+m)→Param (k+m))(ℓ:Param (k+m)→Fin R)
    (hRep:∀q∈Q,p0 q∈P∧q=p0 q+shiftPoint (ω (ℓ q))-unitOrigin u)
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)):
    (affineCellCount (B:=B) (N:=N) F Q (fun q=>S (p0 q))).card≤
      R*5^k*(affineCellCount (B:=B) (N:=N) F P S).card:=by
  let δ:=baseScale B N
  have hδ:=baseScale_pos B N
  rw [affineCellCount_exact,affineCellCount_exact,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g hg
  let θ:=directionCenter B N g
  let A:=(P.filter fun p=>g∈S p).image (graphOffset θ)
  let A' := (Q.filter fun q=>g∈S (p0 q)).image (graphOffset θ)
  let T:=fun j:Fin R=>A.image (fun a=>a+graphOffset θ (shiftPoint (ω j))-graphOffset θ (unitOrigin u))
  have hSub:A'⊆Finset.univ.biUnion T:=by
    intro y hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hqQ,hqS⟩:=Finset.mem_filter.mp hq
    have h:=hRep q hqQ
    refine Finset.mem_biUnion.mpr ⟨ℓ q,Finset.mem_univ _,Finset.mem_image.mpr ⟨graphOffset θ (p0 q),?_,?_⟩⟩
    · exact Finset.mem_image.mpr ⟨p0 q,Finset.mem_filter.mpr ⟨h.1,hqS⟩,rfl⟩
    · calc
        _=graphOffset θ (p0 q+shiftPoint (ω (ℓ q))-unitOrigin u):=by rw [graphOffset_sub,graphOffset_add]
        _=graphOffset θ q:=congrArg (graphOffset θ) h.2.symm
  have hT:∀j:Fin R,projectionCoverCount δ (T j)≤projectionCoverCount δ A*5^k:=by
    intro j
    have he:T j=A.image (fun a=>a+(graphOffset θ (shiftPoint (ω j))-graphOffset θ (unitOrigin u))):=by
      unfold T
      exact Finset.image_congr (fun a _=>by abel)
    rw [he]
    exact projectionCoverCount_translation hδ _ A
  calc
    _≤projectionCoverCount δ (Finset.univ.biUnion T):=Finset.card_le_card (Finset.image_subset_image hSub)
    _≤∑j:Fin R,projectionCoverCount δ (T j):=projectionCoverCount_union δ _ T
    _≤∑j:Fin R,projectionCoverCount δ A*5^k:=Finset.sum_le_sum fun j _=>hT j
    _=_:=by simp [A,θ,δ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
end
end R339.CSWZ
