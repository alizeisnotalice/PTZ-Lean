import R339.CSWZFurstIncidenceCount
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Finite category pigeonhole retaining at least one reciprocal
category-count fraction of a finite set. -/
theorem finite_category_select {I J:Type*}(P:Finset I)(B:Finset J)(f:I→J)(hB:B.Nonempty)(hf:∀p∈P,f p∈B):
    ∃q∈B,P.card≤B.card*(P.filter fun p=>f p=q).card:=by
  obtain ⟨q,hq,hMax⟩:=Finset.exists_max_image B (fun q=>(P.filter fun p=>f p=q).card) hB
  refine ⟨q,hq,?_⟩
  calc
    _=∑r∈B,(P.filter fun p=>f p=r).card:=Finset.card_eq_sum_card_fiberwise hf
    _ ≤ ∑_r∈B,(P.filter fun p=>f p=q).card:=Finset.sum_le_sum hMax
    _=_:=by simp

/-- Actual balanced subset under a finite label map, with equal
nonzero child cardinalities and an exact logarithmic loss. -/
theorem select_balanced_fibers {I J:Type*}(S:Finset I)(f:I→J)(N:ℕ)(hS:S.Nonempty)(hN:S.card≤2^N):
    ∃U⊆S,∃q≤N, U.Nonempty∧
      (∀g∈U.image f,(U.filter fun x=>f x=g).card=2^q)∧
      S.card≤2*(N+1)*U.card:=by
  let P:Finset Unit:={()}
  obtain ⟨V,hV,q,hq,hM,hMass⟩:=actual_almost_cover P (fun _=>S) f N (by simpa [P] using hN)
  have hM':∀g∈V,2^q≤(S.filter fun x=>f x=g).card:=fun g hg=>by simpa [P] using (hM g hg).1
  have hChoose:∀g:J,∃W:Finset I,g∈V→W⊆S.filter (fun x=>f x=g)∧W.card=2^q:=by
    intro g
    by_cases hg:g∈V
    · obtain ⟨W,hW,hC⟩:=Finset.exists_subset_card_eq (hM' g hg)
      exact ⟨W,fun _=>⟨hW,hC⟩⟩
    · exact ⟨∅,fun h=>(hg h).elim⟩
  choose W hW using hChoose
  let U:=V.biUnion W
  have hSub:U⊆S:=fun x hx=>by
    obtain ⟨g,hg,hx⟩:=Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ((hW g hg).1 hx)).1
  have hUV:U.image f=V:=by
    ext g
    constructor
    · intro hg
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hg
      obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
      rwa [←(Finset.mem_filter.mp ((hW v hv).1 hx)).2] at hv
    · intro hg
      have hC:0<(W g).card:=by rw [(hW g hg).2];positivity
      obtain ⟨x,hx⟩:=Finset.card_pos.mp hC
      exact Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨g,hg,hx⟩,(Finset.mem_filter.mp ((hW g hg).1 hx)).2⟩
  have hFib:∀g∈V,U.filter (fun x=>f x=g)=W g:=by
    intro g hg
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hfx⟩:=Finset.mem_filter.mp hx
      obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
      have he:v=g:=(Finset.mem_filter.mp ((hW v hv).1 hx)).2.symm.trans hfx
      rwa [←he]
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨g,hg,hx⟩,(Finset.mem_filter.mp ((hW g hg).1 hx)).2⟩
  have hCount:U.card=V.card*2^q:=by
    rw [Finset.card_eq_sum_card_fiberwise (fun x hx=>Finset.mem_image_of_mem f hx),hUV]
    calc
      _=∑_g∈V,2^q:=Finset.sum_congr rfl fun g hg=>by rw [hFib g hg,(hW g hg).2]
      _=_:=by simp
  have hRet:S.card≤2*(N+1)*U.card:=by
    have H:(S.card:ℝ) ≤ (2*((N:ℝ)+1))*((2^q:ℕ):ℝ)*V.card:=by simpa [P] using hMass
    have H':(S.card:ℝ)≤(2*((N:ℝ)+1))*(U.card:ℝ):=H.trans_eq (by rw [hCount];push_cast;ring)
    exact_mod_cast H'
  refine ⟨U,hSub,q,hq,?_,?_,hRet⟩
  · exact Finset.card_pos.mp (by
      by_contra! h
      have he:U.card=0:=by omega
      rw [he,mul_zero] at hRet
      exact (Nat.not_le_of_lt hS.card_pos) hRet)
  · rw [hUV]
    exact fun g hg=> (congrArg Finset.card (hFib g hg)).trans (hW g hg).2

/-- Two-level balancing, preserving every chosen parent fiber, with
dyadic common parent count and common child count. This is the
uniformity step in source I 5.5.1, proved as an actual finite trim. -/
theorem balance_shading_family {I J H:Type*}(P:Finset I)(S:I→Finset J)(f:J→H)(N:ℕ)
    (hP:∀p∈P,(S p).Nonempty∧(S p).card≤2^N):
    ∃Q⊆P,∃U:I→Finset J,∃a≤N,∃b≤N,
      P.card≤(N+1)^2*Q.card∧
      (∀p∈Q,U p⊆S p∧(U p).card=2^a*2^b∧
        (∀g∈(U p).image f,((U p).filter fun x=>f x=g).card=2^a)∧
        (S p).card≤4*(N+1)*(U p).card):=by
  have hChoose:∀p:I,∃V:Finset J,∃a:ℕ,p∈P→V⊆S p∧a≤N∧V.Nonempty∧
      (∀g∈V.image f,(V.filter fun x=>f x=g).card=2^a)∧(S p).card≤2*(N+1)*V.card:=by
    intro p
    by_cases hp:p∈P
    · obtain ⟨V,hV,a,ha,hVN,hFib,hRet⟩:=select_balanced_fibers (S p) f N (hP p hp).1 (hP p hp).2
      exact ⟨V,a,fun _=>⟨hV,ha,hVN,hFib,hRet⟩⟩
    · exact ⟨∅,0,fun h=>(hp h).elim⟩
  choose V a hVa using hChoose
  let lab:=fun p=> (a p,Nat.log 2 ((V p).image f).card)
  let B:=Finset.range (N+1)×ˢFinset.range (N+1)
  have hMaps:∀p∈P,lab p∈B:=by
    intro p hp
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hVa p hp).2.1),?_⟩
    have H:((V p).image f).card≤2^N:=Finset.card_image_le.trans ((Finset.card_le_card (hVa p hp).1).trans (hP p hp).2)
    apply Finset.mem_range.mpr
    have H1:=Nat.log_monotone (b:=2) H
    rw [Nat.log_pow (by norm_num)] at H1
    exact Nat.lt_succ_of_le H1
  obtain ⟨z,hz,hQ⟩:=finite_category_select P B lab ⟨(0,0),by simp [B]⟩ hMaps
  let Q:=P.filter fun p=>lab p=z
  have hQP:Q⊆P:=Finset.filter_subset _ _
  have hzA:z.1≤N:=by have H:=Finset.mem_range.mp (Finset.mem_product.mp hz).1;omega
  have hzB:z.2≤N:=by have H:=Finset.mem_range.mp (Finset.mem_product.mp hz).2;omega
  have hProfile:∀p∈Q,a p=z.1∧2^z.2≤((V p).image f).card∧((V p).image f).card<2^(z.2+1):=by
    intro p hp
    have he:=Finset.mem_filter.mp hp |>.2
    have hPos:0<((V p).image f).card:=Finset.card_pos.mpr ((hVa p (hQP hp)).2.2.1.image _)
    exact ⟨congrArg Prod.fst he,(Nat.log_eq_iff (Or.inr ⟨by norm_num,hPos.ne'⟩)).mp (congrArg Prod.snd he)⟩
  have hTrim:∀p:I,∃W:Finset H,p∈Q→W⊆(V p).image f∧W.card=2^z.2:=by
    intro p
    by_cases hp:p∈Q
    · obtain ⟨W,hW,hC⟩:=Finset.exists_subset_card_eq (hProfile p hp).2.1
      exact ⟨W,fun _=>⟨hW,hC⟩⟩
    · exact ⟨∅,fun h=>(hp h).elim⟩
  choose W hW using hTrim
  let U:=fun p=>(V p).filter fun x=> f x∈W p
  have hU:∀p∈Q,(U p).image f=W p:=by
    intro p hp
    ext g
    constructor
    · intro hg
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hg
      exact (Finset.mem_filter.mp hx).2
    · intro hg
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ((hW p hp).1 hg)
      -- replace the witness membership, not the selected label.
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hg⟩,rfl⟩
  have hFib:∀p∈Q,∀g∈W p,(U p).filter (fun x=>f x=g)=(V p).filter (fun x=>f x=g):=by
    intro p hp g hg
    ext x
    simp [U,hg]
    aesop
  refine ⟨Q,hQP,U,z.1,hzA,z.2,hzB,?_,?_⟩
  · have hDE:(fun p:I=>Classical.propDecidable (lab p=z))=(inferInstance:DecidablePred (fun p:I=>lab p=z)):=Subsingleton.elim _ _
    rw [hDE] at hQ
    simpa [B,Q,pow_two] using hQ
  · intro p hp
    have hP':=hQP hp
    have hA:∀g∈W p,((U p).filter fun x=>f x=g).card=2^z.1:=by
      intro g hg
      rw [hFib p hp g hg,(hVa p hP').2.2.2.1 g ((hW p hp).1 hg),(hProfile p hp).1]
    have hCount:(U p).card=2^z.1*2^z.2:=by
      rw [Finset.card_eq_sum_card_fiberwise (fun x hx=>Finset.mem_image_of_mem f hx),hU p hp]
      calc
        _=∑_g∈W p,2^z.1:=Finset.sum_congr rfl (hA)
        _=_:=by simp [(hW p hp).2];ring
    have hCountV:(V p).card=((V p).image f).card*2^z.1:=by
      rw [Finset.card_eq_sum_card_fiberwise (fun x hx=>Finset.mem_image_of_mem f hx)]
      calc
        _=∑_g∈(V p).image f,2^z.1:=Finset.sum_congr rfl fun g hg=>by rw [(hVa p hP').2.2.2.1 g hg,(hProfile p hp).1]
        _=_:=by simp
    have hBound:(V p).card≤2*(U p).card:=by
      rw [hCountV,hCount,pow_succ] at *
      have H:((V p).image f).card≤2^z.2*2:= (hProfile p hp).2.2.le
      nlinarith only [Nat.mul_le_mul_right (2^z.1) H]
    refine ⟨(Finset.filter_subset _ _).trans (hVa p hP').1,hCount,?_,?_⟩
    · rw [hU p hp]
      exact hA
    · exact ((hVa p hP').2.2.2.2.trans (Nat.mul_le_mul_left _ hBound)).trans_eq (by ring)

end
end R339.CSWZ
