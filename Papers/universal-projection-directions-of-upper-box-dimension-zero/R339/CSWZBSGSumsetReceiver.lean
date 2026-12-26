import R339.CSWZSymmetryCover
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 5000000

lemma difference_double_bound {G:Type*}[AddCommGroup G](S:Finset G)(hS:S.Nonempty){K:ℝ}(hK:0≤K)
    (hSmall:((S-S).card:ℝ)≤K*(S.card:ℝ)):
    (((S-S)+(S-S)).card:ℝ)≤K^4*(S.card:ℝ):=by
  have hSpos:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have h:=Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hS S 2 2
  have he:(S-S)+(S-S)=2•S-2•S:=by
    simp only [two_nsmul]
    ext x
    simp only [Finset.mem_add,Finset.mem_sub]
    constructor
    · rintro ⟨a,⟨a1,h1,a2,h2,rfl⟩,b,⟨b1,h3,b2,h4,rfl⟩,rfl⟩
      exact ⟨a1+b1,⟨a1,h1,b1,h3,rfl⟩,a2+b2,⟨a2,h2,b2,h4,rfl⟩,by abel⟩
    · rintro ⟨a,⟨a1,h1,b1,h3,rfl⟩,b,⟨a2,h2,b2,h4,rfl⟩,rfl⟩
      exact ⟨a1-a2,⟨a1,h1,a2,h2,rfl⟩,b1-b2,⟨b1,h3,b2,h4,rfl⟩,by abel⟩
  rw [he]
  have hR:((2•S-2•S).card:ℝ)≤(((S-S).card:ℝ)/(S.card:ℝ))^4*(S.card:ℝ):=by
    have H:=NNRat.cast_mono (K:=ℝ) h
    push_cast at H
    exact H
  exact hR.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hSpos).mpr hSmall) _) (Nat.cast_nonneg _))

/-- Exact final sum/difference receiver for asymmetric BSG:
intersection with one translate of S−S and actual S within the
symmetry set imply large A', B' and both small sumsets. -/
theorem asym_BSG_from_symmetry {G:Type*}[AddCommGroup G](A B S:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)(hS:S.Nonempty)
    {τ q K:ℝ}(hτ:0<τ)(hq:0<q)(hK:0≤K)
    (hSS:S⊆symmetrySet A τ)(hSmall:((S-S).card:ℝ)≤K*(S.card:ℝ))
    (t:G)(hOverlap:q*(B.card:ℝ)≤((B.filter fun b=>b-t∈S-S).card:ℝ)):
    ∃A'⊆A,∃B'⊆B,τ/2*(A.card:ℝ)≤A'.card∧q*(B.card:ℝ)≤B'.card∧
      ((A'+B').card:ℝ)≤2*K^4/τ*(A.card:ℝ)∧((A'-B').card:ℝ)≤2*K^4/τ*(A.card:ℝ):=by
  obtain ⟨C,hCA,F,hC,hBudget,hCov⟩:=goodCenters_cover A S hA hS hτ hSS
  let H:=S-S
  let B':=B.filter fun b=>b-t∈H
  have hB':B'⊆B:=Finset.filter_subset _ _
  have hH:((H+H).card:ℝ)≤K^4*(S.card:ℝ):=difference_double_bound S hS hK hSmall
  have hSpos:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have hF:((F.card:ℝ))*(K^4*(S.card:ℝ))≤2*K^4/τ*(A.card:ℝ):=by
    apply le_of_mul_le_mul_right _ hτ
    have HH:=mul_le_mul_of_nonneg_left hBudget (show 0≤2*K^4 by positivity)
    field_simp [hτ.ne']
    nlinarith
  have hCount:((F+(H+H)).card:ℝ)≤2*K^4/τ*(A.card:ℝ):=by
    calc
      _≤(F.card:ℝ)*((H+H).card:ℝ):=by exact_mod_cast (Finset.card_add_le (s:=F) (t:=H+H))
      _≤(F.card:ℝ)*(K^4*(S.card:ℝ)):=mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
      _≤_:=hF
  have hPlus:C+B'⊆(F+(H+H)).image (fun x=>x+t):=by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hx
    obtain ⟨f,hf,h,hh,he⟩:=Finset.mem_add.mp (hCov ha)
    have hbH:b-t∈H:=(Finset.mem_filter.mp hb).2
    exact Finset.mem_image.mpr ⟨f+(h+(b-t)),Finset.mem_add.mpr ⟨f,hf,h+(b-t),Finset.mem_add.mpr ⟨h,hh,b-t,hbH,rfl⟩,rfl⟩,by rw [←he];abel⟩
  have hMinus:C-B'⊆(F+(H+H)).image (fun x=>x-t):=by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_sub.mp hx
    obtain ⟨f,hf,h,hh,he⟩:=Finset.mem_add.mp (hCov ha)
    have hbH:b-t∈H:=(Finset.mem_filter.mp hb).2
    obtain ⟨u,hu,v,hv,huv⟩:=Finset.mem_sub.mp hbH
    have hNeg:-(b-t)∈H:=Finset.mem_sub.mpr ⟨v,hv,u,hu,by rw [←huv];abel⟩
    exact Finset.mem_image.mpr ⟨f+(h + -(b-t)),Finset.mem_add.mpr ⟨f,hf,h+ -(b-t),Finset.mem_add.mpr ⟨h,hh,-(b-t),hNeg,rfl⟩,rfl⟩,by rw [←he];abel⟩
  refine ⟨C,hCA,B',hB',hC,hOverlap,?_,?_⟩
  · exact (show ((C+B').card:ℝ)≤(F+(H+H)).card by exact_mod_cast (Finset.card_le_card hPlus).trans Finset.card_image_le).trans hCount
  · exact (show ((C-B').card:ℝ)≤(F+(H+H)).card by exact_mod_cast (Finset.card_le_card hMinus).trans Finset.card_image_le).trans hCount
end
end R339.CSWZ
