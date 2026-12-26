import R339.CSWZFiniteChernoff
namespace R339.CSWZ
open Finset Set
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma card_except_fin {m:ℕ}(i:Fin m):Fintype.card {j:Fin m//j≠i}=m-1:=by
  have he:Fintype.card {j:Fin m//j≠i}=Fintype.card (Fin m)-Fintype.card {j:Fin m//j=i}:=by
    simpa using (Fintype.card_subtype_compl (p:=fun j:Fin m=>j=i))
  rw [he,Fintype.card_fin]
  have H:Fintype.card {j:Fin m//j=i}=1:=Fintype.card_unique
  rw [H]

/-- With independent shifts uniformly from a finite set J embedded
in an additive group, coincidence of two points in different
translates determines at most one shift coordinate. -/
lemma translate_pair_coincidence_count {G J:Type*}[AddCommGroup G][DecidableEq G][Fintype J][DecidableEq J]
    (f:J→G)(hf:Function.Injective f){m:ℕ}{i j:Fin m}(hij:i≠j)(p q:G):
    (Finset.univ.filter (fun ω:Fin m→J=>p+f (ω i)=q+f (ω j))).card≤(Fintype.card J)^(m-1):=by
  let A:=Finset.univ.filter (fun ω:Fin m→J=>p+f (ω i)=q+f (ω j))
  let R:=fun ω:Fin m→J=>fun x:{l:Fin m//l≠i}=>ω x.val
  have hi:Set.InjOn R (A:Set (Fin m→J)):=by
    intro a ha b hb he
    have hOther:∀l:Fin m,l≠i→a l=b l:=fun l hl=>congrFun he ⟨l,hl⟩
    have hj:=hOther j hij.symm
    have hA:p+f (a i)=q+f (a j):=(Finset.mem_filter.mp ha).2
    have hB:p+f (b i)=q+f (b j):=(Finset.mem_filter.mp hb).2
    have hI:a i=b i:=hf (add_left_cancel (hA.trans (congrArg (fun z=>q+f z) hj) |>.trans hB.symm))
    funext l
    by_cases hl:l=i
    · simpa [hl] using hI
    · exact hOther l hl
  change A.card≤_
  rw [←Finset.card_image_of_injOn hi]
  refine (Finset.card_le_univ _).trans_eq ?_
  simp [Fintype.card_fun,card_except_fin i]

/-- Real representations indexed by shift number and an original
point. The point subtype ensures no repeated input-point labels. -/
abbrev TranslateRep (P:Finset G)(m:ℕ):=Fin m×P
def translatePosition {G J:Type*}[AddCommGroup G](P:Finset G)(m:ℕ)(f:J→G)(ω:Fin m→J)(v:TranslateRep P m):G:=v.2.val+f (ω v.1)
def translateUnion {G J:Type*}[AddCommGroup G][DecidableEq G](P:Finset G)(m:ℕ)(f:J→G)(ω:Fin m→J):Finset G:=
    Finset.univ.image (translatePosition P m f ω)
def translateCollisions {G J:Type*}[AddCommGroup G][DecidableEq G](P:Finset G)(m:ℕ)(f:J→G)(ω:Fin m→J):ℕ:=
  (Finset.univ.filter (fun z:TranslateRep P m×TranslateRep P m=>z.1≠z.2∧translatePosition P m f ω z.1=translatePosition P m f ω z.2)).card

/-- Deterministic loss of distinct output points is bounded by the
actual ordered collision count, not by an independent occupancy
assumption. -/
lemma translateUnion_card_lower {G J:Type*}[AddCommGroup G][DecidableEq G](P:Finset G)(m:ℕ)(f:J→G)(ω:Fin m→J):
    m*P.card≤(translateUnion P m f ω).card+translateCollisions P m f ω:=by
  let U:=translateUnion P m f ω
  let g:=translatePosition P m f ω
  have hChoose:∀x:U,∃v:TranslateRep P m,g v=x.val:=by
    intro x
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp x.property
    exact ⟨v,he⟩
  choose r hr using hChoose
  let T:Finset (TranslateRep P m):=Finset.univ.image r
  have hrInj:Function.Injective r:=fun u v h=>Subtype.ext (by rw [←hr u,←hr v,h])
  have hT:T.card=U.card:=by unfold T;rw [Finset.card_image_of_injective _ hrInj,Finset.card_univ,Fintype.card_coe]
  let L:=Finset.univ\T
  let coll:=Finset.univ.filter (fun z:TranslateRep P m×TranslateRep P m=>z.1≠z.2∧g z.1=g z.2)
  let fPair:=fun v:TranslateRep P m=>(v,r ⟨g v,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  have hSub:L.image fPair⊆coll:=by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · intro he
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,he.symm⟩)
    · exact (hr ⟨g v,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩).symm
  have hPairInj:Function.Injective fPair:=fun _ _ h=>congrArg Prod.fst h
  have hL:L.card≤coll.card:=by rw [←Finset.card_image_of_injective L hPairInj];exact Finset.card_le_card hSub
  have hLT:L.card=(Fintype.card (TranslateRep P m))-T.card:=by unfold L;rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ]
  have hR:(Fintype.card (TranslateRep P m))=m*P.card:=by simp [Fintype.card_prod]
  rw [hR,hT] at hLT
  have hU:U.card ≤ m*P.card := by unfold U translateUnion;exact Finset.card_image_le.trans_eq (by simp [hR])
  change _≤U.card+coll.card
  omega

/-- Total collision count over every finite independent sample of
m translates. Terms with equal translate labels vanish; all other
terms use the one-determined-coordinate bound. -/
theorem translate_total_collisions {G J:Type*}[AddCommGroup G][DecidableEq G][Fintype J][DecidableEq J]
    (P:Finset G)(m:ℕ)(f:J→G)(hf:Function.Injective f):
    ∑ω:Fin m→J,translateCollisions P m f ω≤(m*P.card)^2*(Fintype.card J)^(m-1):=by
  unfold translateCollisions
  have H:∀ω:Fin m→J,(Finset.univ.filter (fun z:TranslateRep P m×TranslateRep P m=>z.1≠z.2∧translatePosition P m f ω z.1=translatePosition P m f ω z.2)).card=
    ∑z:TranslateRep P m×TranslateRep P m,if z.1≠z.2∧translatePosition P m f ω z.1=translatePosition P m f ω z.2 then 1 else 0:=by
      intro ω;simp [Finset.sum_boole]
  simp_rw [H]
  rw [Finset.sum_comm]
  have hOne:∀z:TranslateRep P m×TranslateRep P m,(∑ω:Fin m→J,if z.1≠z.2∧translatePosition P m f ω z.1=translatePosition P m f ω z.2 then 1 else 0)≤(Fintype.card J)^(m-1):=by
    rintro ⟨⟨i,p⟩,⟨j,q⟩⟩
    by_cases hij:i=j
    · subst j
      apply (Finset.sum_eq_zero (fun ω _=>?_)).le.trans (Nat.zero_le _)
      split
      rename_i he
      · have heq:p=q:=Subtype.ext (add_right_cancel he.2)
        exact (he.1 (Prod.ext rfl heq)).elim
      · rfl
    · have hne:(⟨i,p⟩:TranslateRep P m)≠⟨j,q⟩:=fun h=>hij (congrArg Prod.fst h)
      simp only [Prod.fst,Prod.snd,hne,true_and,translatePosition]
      simpa [Finset.sum_boole,hij] using translate_pair_coincidence_count f hf hij p.val q.val
  calc
    _≤∑z:TranslateRep P m×TranslateRep P m,(Fintype.card J)^(m-1):=Finset.sum_le_sum fun z _=>hOne z
    _=_:=by simp [Fintype.card_prod,pow_two,Nat.mul_comm]
end
end R339.CSWZ
