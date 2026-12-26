import R339.CSWZSymmetricBSG
import R339.CSWZJointFiberPigeonhole
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

lemma diff_fiber_exact {G:Type*}[AddCommGroup G](B:Finset G)(s:G):
    ((B×ˢB).filter fun p=>p.1-p.2=s).card=(diffRep B s).card:=by
  let T:=(B×ˢB).filter fun p=>p.1-p.2=s
  have h:T.image Prod.snd=diffRep B s:=by
    ext b
    constructor
    · intro hb
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hb
      obtain ⟨hpB,hEq⟩:=Finset.mem_filter.mp hp
      have he:p.2+s=p.1:=by rw [←hEq];abel
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpB).2,he.symm ▸ (Finset.mem_product.mp hpB).1⟩
    · intro hb
      obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hb
      refine Finset.mem_image.mpr ⟨(b+s,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2,h1⟩,?_⟩,rfl⟩
      change b+s-b=s
      abel
  have hI:Set.InjOn (Prod.snd:G×G→G) T:=by
    intro p hp q hq h
    apply Prod.ext _ h
    have hp':p.1-p.2=s:=(Finset.mem_filter.mp hp).2
    have hq':q.1-q.2=s:=(Finset.mem_filter.mp hq).2
    rw [←sub_add_cancel p.1 p.2,hp',←sub_add_cancel q.1 q.2,hq',h]
  rw [←h,Finset.card_image_of_injOn hI]

lemma diff_subset_sum {G:Type*}[AddCommGroup G](B D:Finset G):
    ((B×ˢB).filter fun p=>p.1-p.2∈D).card=∑z∈D,(diffRep B z).card:=by
  let T:=(B×ˢB).filter fun p=>p.1-p.2∈D
  let f:=fun p:G×G=>p.1-p.2
  have h:T.card=∑z∈D,(T.filter fun p=>f p=z).card:=Finset.card_eq_sum_card_fiberwise fun p hp=>(Finset.mem_filter.mp hp).2
  rw [h]
  apply Finset.sum_congr rfl
  intro z hz
  have he:T.filter (fun p=>f p=z)=(B×ˢB).filter (fun p=>p.1-p.2=z):=by
    ext p
    simp only [T,f,Finset.mem_filter]
    constructor
    · exact fun ⟨⟨h1,_⟩,h2⟩=>⟨h1,h2⟩
    · exact fun ⟨h1,h2⟩=>⟨⟨h1,h2.symm ▸ hz⟩,h2⟩
  rw [he,diff_fiber_exact]
/-- Weighted dyadic regularization of a popular difference set:
every retained difference has genuine representations in previous
set, not a relaxed or assumed multiplicity. -/
theorem regular_difference_class {G:Type*}[AddCommGroup G](B D:Finset G)(hB:B.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hPop:τ*(B.card:ℝ)^2≤(((B×ˢB).filter fun p=>p.1-p.2∈D).card:ℝ)):
    let c:ℝ:=τ/(2*((Nat.log 2 (B.card^2)+1:ℕ):ℝ))
    ∃X⊆D,X.Nonempty∧c*(B.card:ℝ)≤X.card∧
      ∀x∈X,c*(B.card:ℝ)^2≤(X.card:ℝ)*(diffRep B x).card:=by
  dsimp
  let J:Finset (G×G):=(B×ˢB).filter fun p=>p.1-p.2∈D
  let f:=fun p:G×G=>p.1-p.2
  have hBpos:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hJN:J.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (mul_pos hτ (sq_pos_of_pos hBpos)).trans_le hPop)
  obtain ⟨T,hTJ,hTN,hTCount,hClass⟩:=joint_fiber_dyadic_class (R:=1) (A:=fun _=>G) J hJN (fun _=>f)
  let X:=T.image f
  have hX:X.Nonempty:=hTN.image _
  have hXD:X⊆D:=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hTJ hp)).2
  let L:ℝ:=(Nat.log 2 (B.card^2)+1:ℕ)
  let c:ℝ:=τ/(2*L)
  have hL:0<L:=by unfold L;positivity
  have hc:0<c:=by unfold c;positivity
  have hCount:(J.card:ℝ)≤L*(T.card:ℝ):=by
    have H:J.card≤B.card^2:=by exact (Finset.card_filter_le _ _).trans_eq (by simp [Finset.card_product,pow_two])
    have H':(Nat.log 2 J.card+1)≤Nat.log 2 (B.card^2)+1:=Nat.add_le_add_right (Nat.log_mono_right H) _
    rw [pow_one] at hTCount
    unfold L
    exact_mod_cast hTCount.trans (Nat.mul_le_mul_right _ H')
  have hFiber:∀x∈X,(fiberSet J f x).card=(diffRep B x).card:=by
    intro x hx
    have hxD:=hXD hx
    have he:fiberSet J f x=(B×ˢB).filter fun p=>p.1-p.2=x:=by
      ext p
      simp only [fiberSet,J,f,Finset.mem_filter]
      constructor
      · exact fun ⟨⟨h1,_⟩,h2⟩=>⟨h1,h2⟩
      · exact fun ⟨h1,h2⟩=>⟨⟨h1,h2.symm ▸ hxD⟩,h2⟩
    rw [he,diff_fiber_exact]
  have hTsum:(T.card:ℝ)=∑x∈X,((fiberSet T f x).card:ℝ):=by exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun p hp=>Finset.mem_image_of_mem f hp)
  have hAll:∀x∈X,c*(B.card:ℝ)^2≤(X.card:ℝ)*(diffRep B x).card:=by
    intro x hx
    have h1:(T.card:ℝ)≤(X.card:ℝ)*(2*(diffRep B x).card):=by
      rw [hTsum]
      calc
        _≤∑y∈X,2*((diffRep B x).card:ℝ):=by
          apply Finset.sum_le_sum
          intro y hy
          have H:=hClass 0 y hy x hx
          rw [hFiber y hy,hFiber x hx] at H
          have hF:=fiberSet_card_le hTJ f y
          rw [hFiber y hy] at hF
          exact_mod_cast hF.trans H.le
        _=_:=by simp
    have H:=hPop.trans (hCount.trans (mul_le_mul_of_nonneg_left h1 hL.le))
    apply le_of_mul_le_mul_right _ (show 0<2*L by positivity)
    unfold c
    field_simp [hL.ne']
    nlinarith
  have hXlow:c*(B.card:ℝ)≤(X.card:ℝ):=by
    obtain ⟨x,hx⟩:=hX
    have H:=hAll x hx
    have hD:((diffRep B x).card:ℝ)≤(B.card:ℝ):=by exact_mod_cast diffRep_le B x
    apply le_of_mul_le_mul_right _ hBpos
    nlinarith [H.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg X.card))]
  exact ⟨X,hXD,hX,hXlow,hAll⟩
end
end R339.CSWZ
