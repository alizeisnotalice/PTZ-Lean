import Mathlib
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

def neighbors {I:Type*}(A:Finset I)(E:I→I→Prop)(v:I):Finset I:=A.filter fun u=>E u v
def commonNeighbors {I:Type*}(A:Finset I)(E:I→I→Prop)(u v:I):Finset I:=A.filter fun x=>E u x∧E v x
def edges {I:Type*}(A:Finset I)(E:I→I→Prop):Finset (I×I):=(A×ˢA).filter fun p=>E p.1 p.2
def badPairs {I:Type*}(A U:Finset I)(E:I→I→Prop)(l:ℝ):Finset (I×I):=(U×ˢU).filter fun p=>((commonNeighbors A E p.1 p.2).card:ℝ)<l*A.card

lemma edge_sum {I:Type*}(A:Finset I)(E:I→I→Prop):
    (edges A E).card=∑v∈A,(neighbors A E v).card:=by
  let F:=edges A E
  change F.card=_
  have H:F.card=∑v∈A,(F.filter fun p=>p.2=v).card:=Finset.card_eq_sum_card_fiberwise (fun p hp=>(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
  rw [H]
  apply Finset.sum_congr rfl
  intro v hv
  let T:=F.filter fun p=>p.2=v
  have he:T.image Prod.fst=neighbors A E v:=by
    ext u
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨hpF,hEq⟩:=Finset.mem_filter.mp hp
      obtain ⟨hpA,hE⟩:=Finset.mem_filter.mp hpF
      rw [hEq] at hE
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpA).1,hE⟩
    · intro hu
      obtain ⟨huA,huE⟩:=Finset.mem_filter.mp hu
      exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA,hv⟩,huE⟩,rfl⟩,rfl⟩
  have hI:Set.InjOn (Prod.fst:I×I→I) T:=by
    intro p hp q hq h
    exact Prod.ext h ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  rw [←he,Finset.card_image_of_injOn hI]

lemma bad_pair_sum {I:Type*}(A:Finset I)(E:I→I→Prop)(l:ℝ)(hl:0≤l):
    ∑v∈A,((badPairs A (neighbors A E v) E l).card:ℝ)≤l*(A.card:ℝ)^3:=by
  let D:=badPairs A A E l
  have he:∀v:I,(badPairs A (neighbors A E v) E l)=D.filter fun p=>E p.1 v∧E p.2 v:=by
    intro v
    ext p
    simp only [badPairs,neighbors,D,Finset.mem_filter,Finset.mem_product]
    tauto
  simp_rw [he,←Finset.sum_boole]
  rw [Finset.sum_comm]
  calc
    _=∑p∈D,((commonNeighbors A E p.1 p.2).card:ℝ):=by simp only [commonNeighbors];simp_rw [Finset.sum_boole]
    _≤∑p∈D,l*(A.card:ℝ):=Finset.sum_le_sum fun p hp=>(Finset.mem_filter.mp hp).2.le
    _≤∑p∈A×ˢA,l*(A.card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _=>mul_nonneg hl (Nat.cast_nonneg _)
    _=_:=by rw [show A×ˢA=A×ˢA from rfl,Finset.sum_const,Finset.card_product];norm_num [nsmul_eq_mul];ring

/-- A genuine finite dependent random choice bound with explicit
parameters. One neighborhood has size Ω(density*|A|) and the number
of bad ordered pairs is at most |U|²/32. -/
theorem choose_dense_neighborhood {I:Type*}(A:Finset I)(hA:A.Nonempty)(E:I→I→Prop)
    {θ:ℝ}(hθ:0<θ)(hθ1:θ≤1)(hEdges:θ*(A.card:ℝ)^2≤(edges A E).card):
    ∃v∈A,let U:=neighbors A E v
      θ*(A.card:ℝ)/2≤(U.card:ℝ)∧
      ((badPairs A U E (θ^2/64)).card:ℝ)≤(U.card:ℝ)^2/32:=by
  let N:ℝ:=A.card
  have hN:0<N:=by unfold N;exact_mod_cast hA.card_pos
  let F:=fun v:I=>((neighbors A E v).card:ℝ)
  let B:=fun v:I=>((badPairs A (neighbors A E v) E (θ^2/64)).card:ℝ)
  have hE:θ*N^2≤∑v∈A,F v:=by simpa [F,N,edge_sum,Nat.cast_sum] using hEdges
  have hCS:(∑v∈A,F v)^2≤N*(∑v∈A,(F v)^2):=by
    simpa [N] using Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) A (fun _=>1) F
  have hSum:θ^2*N^3≤∑v∈A,(F v)^2:=by
    apply le_of_mul_le_mul_left _ hN
    have H:(θ*N^2)^2≤(∑v∈A,F v)^2:=sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity:0≤θ*N^2),abs_of_nonneg (Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _)])
    nlinarith [H.trans hCS]
  have hBad:∑v∈A,B v≤(θ^2/64)*N^3:=bad_pair_sum A E (θ^2/64) (by positivity)
  let V:=fun v:I=>(F v)^2-32*B v
  have hV:θ^2*N^3/2≤∑v∈A,V v:=by
    unfold V
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    linarith
  obtain ⟨v,hv,hMax⟩:=Finset.exists_max_image A V hA
  have hMaxSum:∑u∈A,V u≤N*V v:=by
    exact (Finset.sum_le_sum fun u hu=>hMax u hu).trans_eq (by simp [N])
  have hGood:θ^2*N^2/2≤V v:=le_of_mul_le_mul_left (by nlinarith [hV.trans hMaxSum]) hN
  have hB:0≤B v:=by unfold B;positivity
  have hF:0≤F v:=by unfold F;positivity
  have hs:θ*N/2≤F v:=by
    by_contra! hc
    have H:0≤θ*N/2-F v:=sub_nonneg.mpr hc.le
    have H':0≤θ*N/2+F v:=by positivity
    have hd:=mul_nonneg H H'
    have hθN:0<θ*N:=mul_pos hθ hN
    have he:0<(θ*N)^2:=sq_pos_of_pos hθN
    dsimp [V] at hGood
    nlinarith
  refine ⟨v,hv,hs,?_⟩
  change B v≤(F v)^2/32
  dsimp [V] at hGood
  nlinarith

def goodCore {I:Type*}(A U:Finset I)(E:I→I→Prop)(l:ℝ):Finset I:=
  U.filter fun u=>((U.filter fun v=>((commonNeighbors A E u v).card:ℝ)<l*A.card).card:ℝ)≤(U.card:ℝ)/4

lemma bad_degree_sum {I:Type*}(A U:Finset I)(E:I→I→Prop)(l:ℝ):
    (badPairs A U E l).card=∑u∈U,(U.filter fun v=>((commonNeighbors A E u v).card:ℝ)<l*A.card).card:=by
  let b:=fun u v:I=>((commonNeighbors A E u v).card:ℝ)<l*A.card
  have h:(badPairs A U E l)=(U.biUnion fun u=>(U.filter (b u)).image (Prod.mk u)):=by
    ext p
    simp only [badPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_biUnion,Finset.mem_image,b]
    constructor
    · intro hp
      exact ⟨p.1,hp.1.1,p.2,⟨hp.1.2,hp.2⟩,by simp⟩
    · rintro ⟨u,hu,v,hv,rfl⟩
      exact ⟨⟨hu,hv.1⟩,hv.2⟩
  rw [h,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro u hu
    exact Finset.card_image_of_injective _ (Prod.mk_right_injective u)
  · intro u hu v hv hne
    unfold Function.onFun
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst he).symm

lemma commonNeighbors_comm {I:Type*}(A:Finset I)(E:I→I→Prop)(u v:I):
    commonNeighbors A E u v=commonNeighbors A E v u:=by ext x;simp [commonNeighbors,and_comm,and_left_comm]

/-- Pruning high bad degree vertices keeps seven eighths of the
chosen neighborhood. Each pair in the core has a large set of
intermediate vertices with large common-neighbor counts to both. -/
theorem prune_dense_neighborhood {I:Type*}(A U:Finset I)(hU:U.Nonempty)(E:I→I→Prop)(l:ℝ)
    (hBad:((badPairs A U E l).card:ℝ)≤(U.card:ℝ)^2/32):
    let V:=goodCore A U E l
    V⊆U∧(7/8:ℝ)*(U.card:ℝ)≤V.card∧
      ∀a∈V,∀b∈V,(U.card:ℝ)/2≤((U.filter fun x=>l*A.card≤(commonNeighbors A E a x).card∧l*A.card≤(commonNeighbors A E b x).card).card:ℝ):=by
  dsimp
  let V:=goodCore A U E l
  let F:=fun u:I=>U.filter fun x=>((commonNeighbors A E u x).card:ℝ)<l*A.card
  have hV:V⊆U:=Finset.filter_subset _ _
  have hUpos:0<(U.card:ℝ):=by exact_mod_cast hU.card_pos
  have hSum:∑u∈U,((F u).card:ℝ)≤(U.card:ℝ)^2/32:=by
    simpa [F,bad_degree_sum,Nat.cast_sum] using hBad
  have hBadV:(((U\V).card:ℝ))≤(U.card:ℝ)/8:=by
    apply le_of_mul_le_mul_right _ hUpos
    have H:(U\V).card*(U.card:ℝ)/4≤∑u∈U,((F u).card:ℝ):=by
      calc
        _=∑u∈U\V,(U.card:ℝ)/4:=by simp;ring
        _≤∑u∈U\V,((F u).card:ℝ):=by
          apply Finset.sum_le_sum
          intro u hu
          have H:¬((F u).card:ℝ)≤(U.card:ℝ)/4:=fun h=>(Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,h⟩)
          exact (not_le.mp H).le
        _≤_:=Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _=>Nat.cast_nonneg _
    linarith [H.trans hSum]
  have hCard:((U\V).card:ℝ)+(V.card:ℝ)=(U.card:ℝ):=by exact_mod_cast Finset.card_sdiff_add_card_eq_card hV
  refine ⟨hV,by linarith,?_⟩
  intro a ha b hb
  let W:=U.filter fun x=>l*(A.card:ℝ)≤(commonNeighbors A E a x).card∧l*(A.card:ℝ)≤(commonNeighbors A E b x).card
  have hSub:U\W⊆F a∪F b:=by
    intro x hx
    obtain ⟨hxU,hxW⟩:=Finset.mem_sdiff.mp hx
    have H:¬(l*(A.card:ℝ)≤(commonNeighbors A E a x).card∧l*(A.card:ℝ)≤(commonNeighbors A E b x).card):=fun h=>hxW (Finset.mem_filter.mpr ⟨hxU,h⟩)
    push_neg at H
    by_cases h:l*(A.card:ℝ)≤(commonNeighbors A E a x).card
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxU,H h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxU,not_le.mp h⟩)
  have hBadW:((U\W).card:ℝ)≤(F a).card+(F b).card:=by exact_mod_cast (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  have hA:((F a).card:ℝ)≤(U.card:ℝ)/4:=(Finset.mem_filter.mp ha).2
  have hB:((F b).card:ℝ)≤(U.card:ℝ)/4:=(Finset.mem_filter.mp hb).2
  have hCardW:((U\W).card:ℝ)+(W.card:ℝ)=(U.card:ℝ):=by exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change (U.card:ℝ)/2≤(W.card:ℝ)
  linarith
end
end R339.CSWZ
