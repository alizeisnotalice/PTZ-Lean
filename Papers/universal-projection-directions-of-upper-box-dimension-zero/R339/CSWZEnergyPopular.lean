import R339.CSWZSymmetryEnergy
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise Combinatorics.Additive
noncomputable section
set_option maxHeartbeats 4000000

lemma addEnergy_diff_sum {G:Type*}[AddCommGroup G](A B:Finset G):
    Finset.addEnergy A B=∑p∈B×ˢB,(diffRep A (p.1-p.2)).card:=by
  let T:=((A×ˢA)×ˢ(B×ˢB)).filter fun x:(G×G)×G×G=>x.1.1+x.2.1=x.1.2+x.2.2
  change T.card=_
  rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=B×ˢB) (fun p hp=>(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
  apply Finset.sum_congr rfl
  intro p hp
  let F:=T.filter fun z=>z.2=p
  have hIm:F.image (fun z=>z.1.1)=diffRep A (p.1-p.2):=by
    ext a
    constructor
    · intro ha
      obtain ⟨⟨⟨a,b⟩,c,d⟩,hz,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨hzT,hcd⟩:=Finset.mem_filter.mp hz
      obtain ⟨hProd,hEq⟩:=Finset.mem_filter.mp hzT
      obtain ⟨haA,hbA⟩:=Finset.mem_product.mp (Finset.mem_product.mp hProd).1
      have H:a+(p.1-p.2)=b:=by
        change (c,d)=p at hcd
        rw [←hcd]
        change a+c=b+d at hEq
        calc
          _=(a+c)-d:=by abel
          _=(b+d)-d:=congrArg (fun z:G=>z-d) hEq
          _=b:=by abel
      exact Finset.mem_filter.mpr ⟨haA,H.symm ▸ hbA⟩
    · intro ha
      obtain ⟨haA,haB⟩:=Finset.mem_filter.mp ha
      refine Finset.mem_image.mpr ⟨((a,a+(p.1-p.2)),p),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨haA,haB⟩,hp⟩,?_⟩,rfl⟩,rfl⟩
      change a+p.1=(a+(p.1-p.2))+p.2
      abel
  have hInj:Set.InjOn (fun z:(G×G)×G×G=>z.1.1) F:=by
    intro x hx y hy he
    have hxP: x.2=p:=(Finset.mem_filter.mp hx).2
    have hyP:y.2=p:=(Finset.mem_filter.mp hy).2
    have hxE:= (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hyE:= (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    apply Prod.ext _ (hxP.trans hyP.symm)
    refine Prod.ext he ?_
    change x.1.1=y.1.1 at he
    change x.1.1+x.2.1=x.1.2+x.2.2 at hxE
    change y.1.1+y.2.1=y.1.2+y.2.2 at hyE
    rw [hxP,he,←hyP,hyE] at hxE
    exact add_right_cancel hxE.symm
  rw [←hIm,Finset.card_image_of_injOn hInj]

theorem energy_popular_pairs {G:Type*}[AddCommGroup G](A B:Finset G)(hA:A.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hE:τ*(A.card:ℝ)*(B.card:ℝ)^2≤Finset.addEnergy A B):
    (τ/2)*(B.card:ℝ)^2≤(((B×ˢB).filter fun p=>p.1-p.2∈symmetrySet A (τ/2)).card:ℝ):=by
  let T:=(B×ˢB).filter fun p=>p.1-p.2∈symmetrySet A (τ/2)
  have hApos:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hT:T⊆B×ˢB:=Finset.filter_subset _ _
  have hUp:(Finset.addEnergy A B:ℝ)≤(A.card:ℝ)*(T.card:ℝ)+(τ/2)*(A.card:ℝ)*(B.card:ℝ)^2:=by
    rw [addEnergy_diff_sum,Nat.cast_sum,←Finset.sum_sdiff hT]
    rw [add_comm]
    apply add_le_add
    · calc
        _≤∑p∈T,(A.card:ℝ):=Finset.sum_le_sum fun p _=>by exact_mod_cast diffRep_le A (p.1-p.2)
        _=_:=by simp;ring
    · calc
        _≤∑p∈(B×ˢB)\T,(τ/2)*(A.card:ℝ):=by
          apply Finset.sum_le_sum
          intro p hp
          have hnot:p.1-p.2∉symmetrySet A (τ/2):=fun h=>(Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩)
          exact (not_le.mp (mt (symm_iff hA (by positivity:0<τ/2)).mpr hnot)).le
        _≤∑p∈B×ˢB,(τ/2)*(A.card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _=>by positivity
        _=_:=by simp [Finset.card_product];ring
  apply le_of_mul_le_mul_right _ hApos
  change τ/2*(B.card:ℝ)^2*(A.card:ℝ)≤(T.card:ℝ)*(A.card:ℝ)
  linarith [hE.trans hUp]

end
end R339.CSWZ
