import Mathlib
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Image of the actual restricted incidence fiber. -/
def actualFiberImage {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(Y:I→B)(a:A):Finset B:=
  (T.filter fun z=>X z=a).image Y

lemma actualFiberImage_mem {I A B:Type*}[DecidableEq A][DecidableEq B]
    {T:Finset I}{X:I→A}{Y:I→B}{a:A}{b:B}:
    b∈actualFiberImage T X Y a↔∃z∈T,X z=a∧Y z=b:=by
  simp only [actualFiberImage,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,hX⟩,hY⟩
    exact ⟨x,hx,hX,hY⟩
  · rintro ⟨x,hx,hX,hY⟩
    exact ⟨x,⟨hx,hX⟩,hY⟩

lemma actualFiberImage_nonempty {I A B:Type*}[DecidableEq A][DecidableEq B]
    {T:Finset I}{X:I→A}{Y:I→B}{a:A}(ha:a∈T.image X):
    (actualFiberImage T X Y a).Nonempty:=by
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha
  exact ⟨Y z,actualFiberImage_mem.mpr ⟨z,hz,rfl,rfl⟩⟩

/-- Exact number of occupied pairs is a sum of actual restricted
image counts, rather than a count with incidence multiplicities. -/
lemma actual_pair_card_sum {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(Y:I→B):
    (T.image fun z=>(X z,Y z)).card=∑a∈T.image X,(actualFiberImage T X Y a).card:=by
  let R:=T.image fun z=>(X z,Y z)
  let A0:=T.image X
  have hR:∀z∈R,z.1∈A0:=by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem _ hx
  have hEq:R.card=∑a∈A0,(R.filter fun z=>z.1=a).card:=Finset.card_eq_sum_card_fiberwise hR
  rw [hEq]
  apply Finset.sum_congr rfl
  intro a ha
  have H:R.filter (fun z=>z.1=a)=(actualFiberImage T X Y a).image (fun b=>(a,b)):=by
    ext z
    constructor
    · intro hz
      obtain ⟨hzR,hza⟩:=Finset.mem_filter.mp hz
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hzR
      exact Finset.mem_image.mpr ⟨Y x,actualFiberImage_mem.mpr ⟨x,hx,hza,rfl⟩,Prod.ext hza.symm rfl⟩
    · intro hz
      obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨x,hx,hxa,hxb⟩:=actualFiberImage_mem.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hx,Prod.ext hxa hxb⟩,rfl⟩
  rw [H,Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)]

lemma actual_pair_card_swap {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(Y:I→B):
    (T.image fun z=>(X z,Y z)).card=(T.image fun z=>(Y z,X z)).card:=by
  have H:(T.image fun z=>(Y z,X z))=(T.image fun z=>(X z,Y z)).image Prod.swap:=by
    rw [Finset.image_image]
    rfl
  rw [H,Finset.card_image_of_injective _ Prod.swap_injective]

lemma actualFiberImage_union_bound {I A B C:Type*}[DecidableEq A][DecidableEq B][DecidableEq C]
    (T:Finset I)(X:I→A)(D:I→B)(F:I→C)(a:A)
    {H:ℝ}(hH:∀d∈actualFiberImage T X D a,
      ((actualFiberImage T (fun z=>(X z,D z)) F (a,d)).card:ℝ)≤H):
    ((actualFiberImage T X F a).card:ℝ)≤H*(actualFiberImage T X D a).card:=by
  let S:=actualFiberImage T X D a
  let R:=fun d=>actualFiberImage T (fun z=>(X z,D z)) F (a,d)
  have hSub:actualFiberImage T X F a⊆S.biUnion R:=by
    intro c hc
    obtain ⟨z,hz,hxa,hfc⟩:=actualFiberImage_mem.mp hc
    exact Finset.mem_biUnion.mpr ⟨D z,actualFiberImage_mem.mpr ⟨z,hz,hxa,rfl⟩,
      actualFiberImage_mem.mpr ⟨z,hz,Prod.ext hxa rfl,hfc⟩⟩
  calc
    _≤((S.biUnion R).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _≤∑d∈S,((R d).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
    _≤∑_d∈S,H:=Finset.sum_le_sum hH
    _=_:=by simp [nsmul_eq_mul,mul_comm,S]

/-- Actual popular fine affine cell estimate, after joint fiber
regularization. The only geometric input is the finite multiplicity
of affine cells for a slablet-direction pair; the actual scalar
gain is supplied independently by the sparse-size theorem. -/
theorem actual_popular_slablet_bound {I A B C:Type*}[DecidableEq A][DecidableEq B][DecidableEq C]
    (T:Finset I)(hT:T.Nonempty)(X:I→A)(D:I→B)(F:I→C)
    {M K H L g:ℝ}(hM:0<M)(hK:0≤K)(hH:0≤H)(hL:0≤L)(hg:0<g)
    (hD:∀a∈T.image X,((actualFiberImage T X D a).card:ℝ)≤K*M)
    (hGeom:∀a∈T.image X,∀d∈actualFiberImage T X D a,
      ((actualFiberImage T (fun z=>(X z,D z)) F (a,d)).card:ℝ)≤H)
    (hGain:g*(T.image X).card*M≤(T.image F).card)
    (hComp:∀b∈T.image F,∀c∈T.image F,
      ((actualFiberImage T F X b).card:ℝ)≤L*(actualFiberImage T F X c).card):
    ∀b∈T.image F,((actualFiberImage T F X b).card:ℝ)≤L*H*K/g:=by
  have hTot:∑b∈T.image F,((actualFiberImage T F X b).card:ℝ)≤H*K*M*(T.image X).card:=by
    have hEq:(∑b∈T.image F,((actualFiberImage T F X b).card:ℝ))=∑a∈T.image X,((actualFiberImage T X F a).card:ℝ):=by
      exact_mod_cast ((actual_pair_card_sum T F X).symm.trans ((actual_pair_card_swap T F X).trans (actual_pair_card_sum T X F)))
    rw [hEq]
    calc
      _≤∑a∈T.image X,H*(actualFiberImage T X D a).card:=Finset.sum_le_sum (fun a ha=>actualFiberImage_union_bound T X D F a (hGeom a ha))
      _≤∑_a∈T.image X,H*(K*M):=Finset.sum_le_sum (fun a ha=>mul_le_mul_of_nonneg_left (hD a ha) hH)
      _=_:=by simp [nsmul_eq_mul];ring
  intro b hb
  let W:ℝ:=(actualFiberImage T F X b).card
  have hSum:((T.image F).card:ℝ)*W≤L*(∑c∈T.image F,((actualFiberImage T F X c).card:ℝ)):=by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum fun c hc=>hComp b hb c hc)
  have hTop:((T.image F).card:ℝ)*W≤L*(H*K*M*(T.image X).card):=
    hSum.trans (mul_le_mul_of_nonneg_left hTot hL)
  have hW:0≤W:=by positivity
  have hX:0<((T.image X).card:ℝ):=by exact_mod_cast (hT.image X).card_pos
  have H2:=mul_le_mul_of_nonneg_right hGain hW
  have H3:(g*W)*(M*(T.image X).card)≤(L*H*K)*(M*(T.image X).card):=by
    calc
      _=(g*(T.image X).card*M)*W:=by ring
      _≤_:=H2.trans hTop
      _=_:=by ring
  exact (le_div_iff₀ hg).mpr (by have H4:=le_of_mul_le_mul_right H3 (mul_pos hM hX);nlinarith only [H4])

/-- A separate exact final incidence budget: no local affine cells
are counted as distinct merely because they arise from different
point buckets. Every overlap is paid by an actual receiver count. -/
theorem actual_sum_fiber_upper {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(F:I→B){K:ℝ}
    (hK:∀b∈T.image F,((actualFiberImage T F X b).card:ℝ)≤K):
    (∑a∈T.image X,((actualFiberImage T X F a).card:ℝ))≤K*(T.image F).card:=by
  have hEq:(∑a∈T.image X,((actualFiberImage T X F a).card:ℝ))=∑b∈T.image F,((actualFiberImage T F X b).card:ℝ):=by
    exact_mod_cast ((actual_pair_card_sum T X F).symm.trans ((actual_pair_card_swap T X F).trans (actual_pair_card_sum T F X)))
  rw [hEq]
  calc
    _≤∑_b∈T.image F,K:=Finset.sum_le_sum hK
    _=_:=by simp [nsmul_eq_mul,mul_comm]
end
end R339.CSWZ
