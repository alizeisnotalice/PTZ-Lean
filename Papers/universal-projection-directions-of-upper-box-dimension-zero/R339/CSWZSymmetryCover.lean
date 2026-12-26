import R339.CSWZDifferenceTransfer
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

def goodCenters {G:Type*}[AddCommGroup G](A S:Finset G)(τ:ℝ):Finset G:=
  A.filter fun a=>τ/2*(S.card:ℝ)≤((S.filter fun s=>a+s∈A).card:ℝ)

lemma goodCenters_large {G:Type*}[AddCommGroup G](A S:Finset G)(hA:A.Nonempty)(hS:S.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hSS:S⊆symmetrySet A τ):
    τ/2*(A.card:ℝ)≤(goodCenters A S τ).card:=by
  let C:=goodCenters A S τ
  let F:=fun a:G=>((S.filter fun s=>a+s∈A).card:ℝ)
  have hSpos:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have hC:C⊆A:=Finset.filter_subset _ _
  have hLow:τ*(A.card:ℝ)*(S.card:ℝ)≤∑a∈A,F a:=by
    rw [neighbor_sum]
    calc
      _=∑s∈S,τ*(A.card:ℝ):=by simp;ring
      _≤_:=Finset.sum_le_sum fun s hs=>(symm_iff hA hτ).mp (hSS hs)
  have hUp:∑a∈A,F a≤(C.card:ℝ)*(S.card:ℝ)+τ/2*(A.card:ℝ)*(S.card:ℝ):=by
    rw [←Finset.sum_sdiff hC, add_comm]
    apply add_le_add
    · calc
        _≤∑a∈C,(S.card:ℝ):=Finset.sum_le_sum fun a ha=>by unfold F;exact_mod_cast Finset.card_filter_le _ _
        _=_:=by simp
    · calc
        _≤∑a∈A\C,τ/2*(S.card:ℝ):=by
          apply Finset.sum_le_sum
          intro a ha
          exact (not_le.mp (fun h=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1,h⟩))).le
        _≤∑a∈A,τ/2*(S.card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _=>by positivity
        _=_:=by simp;ring
  apply le_of_mul_le_mul_right _ hSpos
  linarith [hLow.trans hUp]

lemma translate_inter_card {G:Type*}[AddCommGroup G](A S:Finset G)(a:G):
    (((S.filter fun s=>a+s∈A).card:ℝ))≤((A∩(a+ᵥ S)).card:ℝ):=by
  have hSub:(S.filter fun s=>a+s∈A).image (fun s=>a+s)⊆A∩(a+ᵥ S):=by
    intro y hy
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hsS,hsA⟩:=Finset.mem_filter.mp hs
    exact Finset.mem_inter.mpr ⟨hsA,Finset.mem_vadd_finset.mpr ⟨s,hsS,rfl⟩⟩
  exact_mod_cast (show (S.filter fun s=>a+s∈A).card≤(A∩(a+ᵥ S)).card from by rw [←Finset.card_image_of_injective _ (add_right_injective a)];exact Finset.card_le_card hSub)

/-- Actual intersection-aware packing argument. A large subset of
A lies in a union of translates of S−S, with a small translation
budget paid solely by the disjoint original S-translates. -/
theorem goodCenters_cover {G:Type*}[AddCommGroup G](A S:Finset G)(hA:A.Nonempty)(hS:S.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hSS:S⊆symmetrySet A τ):
    ∃C⊆A,∃F:Finset G,τ/2*(A.card:ℝ)≤C.card∧
      τ/2*(F.card:ℝ)*(S.card:ℝ)≤A.card∧C⊆F+(S-S):=by
  let C:=goodCenters A S τ
  have hC:C⊆A:=Finset.filter_subset _ _
  have hLow:=goodCenters_large A S hA hS hτ hSS
  let Z:=C.powerset.filter fun (F:Finset G)=> (F:Set G).PairwiseDisjoint (fun a=>a+ᵥ S)
  have hZN:Z.Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,by simp⟩⟩
  obtain ⟨F,hF⟩:=Z.exists_maximal hZN
  have hFC:F⊆C:=Finset.mem_powerset.mp (Finset.mem_filter.mp hF.1).1
  have hFD:(F:Set G).PairwiseDisjoint (fun a=>a+ᵥ S):=(Finset.mem_filter.mp hF.1).2
  have hDisj:∀a∈F,∀b∈F,a≠b→Disjoint (A∩(a+ᵥ S)) (A∩(b+ᵥ S)):=by
    intro a ha b hb hne
    exact (hFD ha hb hne).mono (Finset.inter_subset_right) (Finset.inter_subset_right)
  have hUnion:F.biUnion (fun a=>A∩(a+ᵥ S))⊆A:=by
    intro a ha
    obtain ⟨f,hf,ha⟩:=Finset.mem_biUnion.mp ha
    exact (Finset.mem_inter.mp ha).1
  have hBudget:τ/2*(F.card:ℝ)*(S.card:ℝ)≤A.card:=by
    calc
      _=∑a∈F,τ/2*(S.card:ℝ):=by simp;ring
      _≤∑a∈F,((A∩(a+ᵥ S)).card:ℝ):=Finset.sum_le_sum fun a ha=>((Finset.mem_filter.mp (hFC ha)).2.trans (translate_inter_card A S a))
      _=(F.biUnion (fun a=>A∩(a+ᵥ S))).card:=by exact_mod_cast (Finset.card_biUnion (fun a ha b hb hne=>hDisj a ha b hb hne)).symm
      _≤_:=by exact_mod_cast Finset.card_le_card hUnion
  have hCov:C⊆F+(S-S):=by
    intro a ha
    by_cases h:a∈F
    · obtain ⟨s,hs⟩:=hS
      exact Finset.mem_add.mpr ⟨a,h,0,Finset.mem_sub.mpr ⟨s,hs,s,hs,sub_self _⟩,add_zero _⟩
    · by_cases hD:∀b∈F,Disjoint (a+ᵥ S) (b+ᵥ S)
      · have H:insert a F∈Z:=by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨ha,hFC⟩),?_⟩
          rw [Finset.coe_insert]
          exact hFD.insert fun b hb _=>hD b hb
        exact (hF.not_gt H (Finset.ssubset_insert h)).elim
      · push_neg at hD
        obtain ⟨b,hb,hND⟩:=hD
        obtain ⟨x,hx1,hx2⟩:=Finset.not_disjoint_iff.mp hND
        obtain ⟨s,hs,he⟩:=Finset.mem_vadd_finset.mp hx1
        obtain ⟨t,ht,he'⟩:=Finset.mem_vadd_finset.mp hx2
        exact Finset.mem_add.mpr ⟨b,hb,t-s,Finset.mem_sub.mpr ⟨t,ht,s,hs,rfl⟩,by
          calc
            b+(t-s)=b+t-s:=by abel
            _=a:=by rw [show b+t=a+s from he'.trans he.symm];abel⟩
  exact ⟨C,hC,F,hLow,hBudget,hCov⟩

end
end R339.CSWZ
