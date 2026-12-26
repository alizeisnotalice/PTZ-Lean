import R339.CSWZDependentChoice
import R339.CSWZEnergyPopular
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

def fourPath {I:Type*}(A U:Finset I)(E:I→I→Prop)(a b:I):Finset (I×I×I):=
  U.biUnion fun x=>((commonNeighbors A E a x)×ˢ(commonNeighbors A E b x)).image (Prod.mk x)

lemma fourPath_card {I:Type*}(A U:Finset I)(E:I→I→Prop)(a b:I):
    (fourPath A U E a b).card=∑x∈U,(commonNeighbors A E a x).card*(commonNeighbors A E b x).card:=by
  unfold fourPath
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun x hx=>by rw [Finset.card_image_of_injective _ (Prod.mk_right_injective x),Finset.card_product]
  · intro x hx y hy hne
    unfold Function.onFun
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst he).symm

lemma fourPath_lower {I:Type*}(A U:Finset I)(E:I→I→Prop)(a b:I){l:ℝ}(hl:0≤l)
    (h: (U.card:ℝ)/2≤((U.filter fun x=>l*(A.card:ℝ)≤(commonNeighbors A E a x).card∧l*(A.card:ℝ)≤(commonNeighbors A E b x).card).card:ℝ)):
    (U.card:ℝ)/2*(l*(A.card:ℝ))^2≤(fourPath A U E a b).card:=by
  let W:=U.filter fun x=>l*(A.card:ℝ)≤(commonNeighbors A E a x).card∧l*(A.card:ℝ)≤(commonNeighbors A E b x).card
  have h0:0≤l*(A.card:ℝ):=mul_nonneg hl (Nat.cast_nonneg _)
  rw [fourPath_card,Nat.cast_sum]
  calc
    _≤(W.card:ℝ)*(l*(A.card:ℝ))^2:=mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _=∑x∈W,(l*(A.card:ℝ))^2:=by simp
    _≤∑x∈W,(((commonNeighbors A E a x).card*(commonNeighbors A E b x).card:ℕ):ℝ):=by
      apply Finset.sum_le_sum
      intro x hx
      push_cast
      rw [pow_two]
      exact mul_le_mul (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2 h0 (Nat.cast_nonneg _)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _=>Nat.cast_nonneg _

def diffQuad {G:Type*}[AddCommGroup G](D:Finset G):Finset (G×G×G×G):=
  D×ˢD×ˢD×ˢD
def diffQuadVal {G:Type*}[AddCommGroup G](p:G×G×G×G):G:=p.1-p.2.1+p.2.2.1-p.2.2.2
def diffQuadFiber {G:Type*}[AddCommGroup G](D:Finset G)(z:G):Finset (G×G×G×G):=
  (diffQuad D).filter fun p=>diffQuadVal p=z

lemma common_unpack {I:Type*}(A:Finset I)(E:I→I→Prop)(a x u:I)(h:u∈commonNeighbors A E a x):u∈A∧E a u∧E x u:=Finset.mem_filter.mp h

lemma paths_le_diffQuad {G:Type*}[AddCommGroup G](A U D:Finset G)(a b:G):
    (fourPath A U (fun x y=>x-y∈D) a b).card≤(diffQuadFiber D (a-b)).card:=by
  classical
  let f:=fun p:G×G×G=>(a-p.2.1,p.1-p.2.1,p.1-p.2.2,b-p.2.2)
  have hf:Function.Injective f:=by
    intro x y h
    have h1: a-x.2.1=a-y.2.1:=congrArg Prod.fst h
    have h2:x.2.1=y.2.1:=sub_right_inj.mp h1
    have h3:x.1-x.2.1=y.1-y.2.1:=congrArg (fun p:G×G×G×G=>p.2.1) h
    rw [h2] at h3
    have h4:x.1=y.1:=sub_left_inj.mp h3
    have h5:b-x.2.2=b-y.2.2:=congrArg (fun p:G×G×G×G=>p.2.2.2) h
    exact Prod.ext h4 (Prod.ext h2 (sub_right_inj.mp h5))
  have hSub:(fourPath A U (fun x y=>x-y∈D) a b).image f⊆diffQuadFiber D (a-b):=by
    intro p hp
    obtain ⟨⟨x,u,v⟩,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨x',hx',hp⟩:=Finset.mem_biUnion.mp hq
    obtain ⟨⟨u',v'⟩,huv,he⟩:=Finset.mem_image.mp hp
    have h1:x'=x:=congrArg Prod.fst he
    have h2:u'=u:=congrArg (fun p:G×G×G=>p.2.1) he
    have h3:v'=v:=congrArg (fun p:G×G×G=>p.2.2) he
    subst x';subst u';subst v'
    obtain ⟨hu,hv⟩:=Finset.mem_product.mp huv
    obtain ⟨huA,hau,hxu⟩:=common_unpack A (fun x y=>x-y∈D) a x u hu
    obtain ⟨hvA,hbv,hxv⟩:=common_unpack A (fun x y=>x-y∈D) b x v hv
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · exact Finset.mem_product.mpr ⟨hau,Finset.mem_product.mpr ⟨hxu,Finset.mem_product.mpr ⟨hxv,hbv⟩⟩⟩
    · unfold f diffQuadVal
      dsimp
      abel
  rw [←Finset.card_image_of_injective _ hf]
  exact Finset.card_le_card hSub

/-- General difference-set BSG path receiver. The actual path
quadruples lie in the popular difference set to the fourth
Cartesian power, with distinct endpoint differences disjoint. -/
theorem four_path_difference_bound {G:Type*}[AddCommGroup G](A U D V:Finset G){L:ℝ}
    (hL:∀a∈V,∀b∈V,L≤(fourPath A U (fun x y=>x-y∈D) a b).card):
    L*((V-V).card:ℝ)≤(D.card:ℝ)^4:=by
  have H:∀z∈V-V,L≤(diffQuadFiber D z).card:=by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_sub.mp hz
    exact (hL a ha b hb).trans (by exact_mod_cast paths_le_diffQuad A U D a b)
  calc
    _=∑z∈V-V,L:=by simp;ring
    _≤∑z∈V-V,((diffQuadFiber D z).card:ℝ):=Finset.sum_le_sum H
    _≤(D.card:ℝ)^4:=by
      -- Same fiber bound over arbitrary target finset.
      have he:∑z∈V-V,(diffQuadFiber D z).card=((V-V).biUnion (diffQuadFiber D)).card:=by
        rw [Finset.card_biUnion]
        intro x hx y hy hne
        unfold Function.onFun
        rw [Finset.disjoint_left]
        intro p hp hq
        exact hne ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
      have hSub:(V-V).biUnion (diffQuadFiber D)⊆diffQuad D:=by
        intro p hp
        obtain ⟨q,hq,hpq⟩:=Finset.mem_biUnion.mp hp
        exact (Finset.mem_filter.mp hpq).1
      have hNat:∑z∈V-V,(diffQuadFiber D z).card≤D.card^4:=by rw [he];exact (Finset.card_le_card hSub).trans_eq (by simp [diffQuad,Finset.card_product,pow_succ,Nat.mul_comm,Nat.mul_left_comm])
      exact_mod_cast hNat
end
end R339.CSWZ
