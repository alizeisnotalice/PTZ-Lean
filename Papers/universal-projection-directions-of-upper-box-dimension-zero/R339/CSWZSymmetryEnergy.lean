import Mathlib.Combinatorics.Additive.Energy
import Mathlib
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 3500000

def diffRep {G:Type*}[AddCommGroup G](A:Finset G)(s:G):Finset G:=
  A.filter fun a=>a+s∈A
def symmetrySet {G:Type*}[AddCommGroup G](A:Finset G)(τ:ℝ):Finset G:=
  (A-A).filter fun s=>τ*(A.card:ℝ)≤(diffRep A s).card

lemma diffRep_le {G:Type*}[AddCommGroup G](A:Finset G)(s:G):(diffRep A s).card≤A.card:=Finset.card_filter_le _ _
lemma diffRep_mem_diff {G:Type*}[AddCommGroup G]{A:Finset G}{s:G}(h:(diffRep A s).Nonempty):s∈A-A:=by
  obtain ⟨a,ha⟩:=h
  obtain ⟨h1,h2⟩:=Finset.mem_filter.mp ha
  exact Finset.mem_sub.mpr ⟨a+s,h2,a,h1,by abel⟩

lemma symm_iff {G:Type*}[AddCommGroup G]{A:Finset G}(hA:A.Nonempty){τ:ℝ}(hτ:0<τ){s:G}:
    s∈symmetrySet A τ↔τ*(A.card:ℝ)≤(diffRep A s).card:=by
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  · intro h
    have hpos:0<((diffRep A s).card:ℝ):=(mul_pos hτ (by exact_mod_cast hA.card_pos)).trans_le h
    exact Finset.mem_filter.mpr ⟨diffRep_mem_diff (Finset.card_pos.mp (by exact_mod_cast hpos)),h⟩

lemma diffRep_total {G:Type*}[AddCommGroup G](A:Finset G):
    ∑s∈A-A,(diffRep A s).card=A.card^2:=by
  let f:=fun p:G×G=>p.1-p.2
  have hIm:(A.product A).image f=A-A:=by
    ext x
    simp only [Finset.mem_image,Finset.mem_product,Finset.mem_sub]
    exact ⟨fun ⟨p,hp,he⟩=>⟨p.1,(Finset.mem_product.mp hp).1,p.2,(Finset.mem_product.mp hp).2,he⟩,fun ⟨a,ha,b,hb,he⟩=>⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,he⟩⟩
  have H: (A.product A).card=∑s∈A-A,((A.product A).filter fun p=>f p=s).card:=Finset.card_eq_sum_card_fiberwise (fun p hp=>hIm ▸ Finset.mem_image_of_mem f hp)
  have hEq:∀s,((A.product A).filter fun p=>f p=s).card=(diffRep A s).card:=by
    intro s
    have he:((A.product A).filter fun p=>f p=s).image Prod.snd=diffRep A s:=by
      ext b
      constructor
      · intro h
        obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
        obtain ⟨hpA,hEq⟩:=Finset.mem_filter.mp hp
        have he:p.2+s=p.1:=by dsimp [f] at hEq;rw [←hEq];abel
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpA).2,he.symm ▸ (Finset.mem_product.mp hpA).1⟩
      · intro hb
        obtain ⟨hbA,hbS⟩:=Finset.mem_filter.mp hb
        exact Finset.mem_image.mpr ⟨(b+s,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbS,hbA⟩,by dsimp [f];abel⟩,rfl⟩
    have hInj:Set.InjOn (Prod.snd:G×G→G) ((A.product A).filter fun p=>f p=s):=by
      intro p hp q hq h
      have hp' :=(Finset.mem_filter.mp hp).2
      have hq':=(Finset.mem_filter.mp hq).2
      apply Prod.ext _ h
      dsimp [f] at hp' hq'
      rw [←sub_add_cancel p.1 p.2,hp',←sub_add_cancel q.1 q.2,hq',h]
    rw [←he,Finset.card_image_of_injOn hInj]
  rw [show A.product A=A×ˢA from rfl,Finset.card_product] at H
  rw [pow_two]
  exact (Finset.sum_congr rfl fun s _=>(hEq s).symm).trans H.symm

lemma symmetry_card_bound {G:Type*}[AddCommGroup G](A:Finset G)(hA:A.Nonempty){τ:ℝ}(hτ:0<τ):
    (symmetrySet A τ).card*τ≤(A.card:ℝ):=by
  have hApos:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  apply le_of_mul_le_mul_right _ hApos
  calc
    _=∑s∈symmetrySet A τ,τ*(A.card:ℝ):=by simp;ring
    _≤∑s∈symmetrySet A τ,((diffRep A s).card:ℝ):=Finset.sum_le_sum fun s hs=>(Finset.mem_filter.mp hs).2
    _≤∑s∈A-A,((diffRep A s).card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _=>Nat.cast_nonneg _
    _=(A.card:ℝ)*(A.card:ℝ):=by exact_mod_cast (diffRep_total A).trans (pow_two A.card)

/-- Joint witness counts from true common-neighbour fibres, and
the Cauchy–Schwarz lower bound. This is the actual combinatorial
symmetry step used by the asymmetric BSG proof. -/
def commonRep {G:Type*}[AddCommGroup G](A:Finset G)(s t:G):Finset G:=
  A.filter fun a=>a+s∈A∧a+t∈A

lemma common_le_diff {G:Type*}[AddCommGroup G](A:Finset G)(s t:G):
    (commonRep A s t).card≤(diffRep A (s-t)).card:=by
  have hSub:(commonRep A s t).image (fun a=>a+t)⊆diffRep A (s-t):=by
    intro b hb
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨haA,h1,h2⟩:=Finset.mem_filter.mp ha
    have he:a+t+(s-t)=a+s:=by abel
    exact Finset.mem_filter.mpr ⟨h2,he.symm ▸ h1⟩
  rw [←Finset.card_image_of_injective _ (add_left_injective t)]
  exact Finset.card_le_card hSub

lemma common_le {G:Type*}[AddCommGroup G](A:Finset G)(s t:G):(commonRep A s t).card≤A.card:=Finset.card_filter_le _ _

lemma common_sum_squares {G:Type*}[AddCommGroup G](A S:Finset G):
    ∑p∈S.product S,((commonRep A p.1 p.2).card:ℝ)=
      ∑a∈A,(((S.filter fun s=>a+s∈A).card:ℝ)^2):=by
  have hEq:∀s t:G,((commonRep A s t).card:ℝ)=∑a∈A, if a+s∈A then if a+t∈A then (1:ℝ) else 0 else 0:=by
    intro s t
    rw [show (fun a:G=>if a+s∈A then if a+t∈A then (1:ℝ) else 0 else 0)=(fun a=>if a+s∈A∧a+t∈A then (1:ℝ) else 0) by funext a;by_cases h:a+s∈A <;> by_cases h':a+t∈A <;> simp [h,h'],Finset.sum_boole]
    rfl
  rw [show S.product S=S×ˢS from rfl,Finset.sum_product]
  simp_rw [hEq,Finset.sum_comm (s:=S) (t:=A)]
  apply Finset.sum_congr rfl
  intro a ha
  have h1:(∑s∈S,if a+s∈A then (1:ℝ) else 0)=((S.filter fun s=>a+s∈A).card:ℝ):=by rw [Finset.sum_boole]
  rw [←h1,pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h:a+x∈A <;> by_cases h':a+y∈A <;> simp [h,h']

lemma neighbor_sum {G:Type*}[AddCommGroup G](A S:Finset G):
    ∑a∈A,((S.filter fun s=>a+s∈A).card:ℝ)=∑s∈S,((diffRep A s).card:ℝ):=by
  simp only [diffRep]
  simp_rw [←Finset.sum_boole]
  rw [Finset.sum_comm]

/-- Ben Green's symmetry set lemma (the actual finite proof, with
Cauchy-Schwarz and popularity counting). -/
theorem symmetry_popular_differences {G:Type*}[AddCommGroup G](A S:Finset G)(hA:A.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hS:S⊆symmetrySet A τ):
    (τ^2/2)*(S.card:ℝ)^2≤(((S.product S).filter fun p=>p.1-p.2∈symmetrySet A (τ^2/2)).card:ℝ):=by
  let F:=fun a:G=>((S.filter fun s=>a+s∈A).card:ℝ)
  have hApos:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hSum:τ*(A.card:ℝ)*(S.card:ℝ)≤∑a∈A,F a:=by
    rw [neighbor_sum]
    calc
      _=∑s∈S,τ*(A.card:ℝ):=by simp;ring
      _≤_:=Finset.sum_le_sum fun s hs=>(symm_iff hA hτ).mp (hS hs)
  have hCS:(∑a∈A,F a)^2≤(A.card:ℝ)*(∑a∈A,(F a)^2):=by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) A (fun _=>1) F
  have hLower:τ^2*(A.card:ℝ)*(S.card:ℝ)^2≤∑p∈S.product S,((commonRep A p.1 p.2).card:ℝ):=by
    rw [common_sum_squares]
    apply le_of_mul_le_mul_right _ hApos
    have h0:0≤τ*(A.card:ℝ)*(S.card:ℝ):=by positivity
    have H:(τ*(A.card:ℝ)*(S.card:ℝ))^2≤(∑a∈A,F a)^2:=by
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg h0,abs_of_nonneg (Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _)])
    nlinarith [H.trans hCS]
  let T:= (S.product S).filter fun p=>p.1-p.2∈symmetrySet A (τ^2/2)
  have hT:T⊆S.product S:=Finset.filter_subset _ _
  have hU:∑p∈S.product S,((commonRep A p.1 p.2).card:ℝ)≤
      (A.card:ℝ)*(T.card:ℝ)+(τ^2/2)*(A.card:ℝ)*(S.card:ℝ)^2:=by
    have he:∑p∈S.product S,((commonRep A p.1 p.2).card:ℝ)=
        (∑p∈T,((commonRep A p.1 p.2).card:ℝ))+∑p∈(S.product S)\T,((commonRep A p.1 p.2).card:ℝ):=by
      rw [add_comm,Finset.sum_sdiff hT]
    rw [he]
    apply add_le_add
    · calc
        _≤∑p∈T,(A.card:ℝ):=Finset.sum_le_sum fun p _=>by exact_mod_cast common_le A p.1 p.2
        _=_:=by simp;ring
    · calc
        _≤∑p∈(S.product S)\T,(τ^2/2)*(A.card:ℝ):=by
          apply Finset.sum_le_sum
          intro p hp
          have hnot:p.1-p.2∉symmetrySet A (τ^2/2):=fun h=>(Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩)
          have hbad:=not_le.mp (mt (symm_iff hA (by positivity:0<τ^2/2)).mpr hnot)
          exact (show ((commonRep A p.1 p.2).card:ℝ)≤(diffRep A (p.1-p.2)).card by exact_mod_cast common_le_diff A p.1 p.2).trans hbad.le
        _≤∑p∈S.product S,(τ^2/2)*(A.card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _=>by positivity
        _=_:=by simp [Finset.card_product];ring
  apply le_of_mul_le_mul_right _ hApos
  change (τ^2/2)*(S.card:ℝ)^2*(A.card:ℝ)≤(T.card:ℝ)*(A.card:ℝ)
  linarith [hLower.trans hU]
end
end R339.CSWZ
