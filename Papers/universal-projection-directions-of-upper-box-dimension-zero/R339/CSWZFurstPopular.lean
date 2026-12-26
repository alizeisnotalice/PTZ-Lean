import R339.CSWZFurstSelection
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Actual finite popular-fiber extraction with integer retention
ratios. A positive original mass lower bound prevents empty retained
fibers without hidden rounding conventions. -/
theorem finite_popular_count {I:Type*}(P:Finset I)(f:I→ℕ)(M A:ℕ)(hM:0 < M)(hA:0 < A)
    (hTop:∀p∈P,f p≤M)(hTotal:P.card*M≤A*(∑p∈P,f p)):
    let Q:=P.filter fun p=>M≤2*A*f p
    P.card≤2*A*Q.card∧∀p∈Q,0 < f p∧M≤2*A*f p:=by
  let Q:=P.filter fun p=>M≤2*A*f p
  have hQ:Q⊆P:=Finset.filter_subset _ _
  have H:2*A*(∑p∈P,f p)≤(2*A*M)*Q.card+M*P.card:=by
    rw [Finset.mul_sum]
    calc
      _≤∑p∈P,((if p∈Q then 2*A*M else 0)+M):=by
        apply Finset.sum_le_sum
        intro p hp
        by_cases h:p∈Q
        · simp only [if_pos h]
          exact (Nat.mul_le_mul_left _ (hTop p hp)).trans (Nat.le_add_right _ _)
        · have H:¬M≤2*A*f p:=fun hh=>h (Finset.mem_filter.mpr ⟨hp,hh⟩)
          simp only [if_neg h,zero_add]
          omega
      _=_:=by
        rw [Finset.sum_add_distrib,←Finset.sum_filter]
        have he:P.filter (fun p=>p∈Q)=Q:=by ext p;simp;exact fun hp=>hQ hp
        rw [he]
        simp
        ring
  refine ⟨?_,?_⟩
  · have HM: M*P.card≤M*(2*A*Q.card):=by nlinarith only [H,hTotal]
    exact (Nat.le_of_mul_le_mul_left HM hM)
  · intro p hp
    have H':M≤2*A*f p:= (Finset.mem_filter.mp hp).2
    refine ⟨?_,H'⟩
    by_contra! h
    change f p ≤ 0 at h
    have he:f p=0:=by omega
    simp [he] at H'
    omega

/-- Select a common positive dyadic occupancy profile on an actual
point-label incidence relation, retaining a reciprocal polynomial
fraction of BOTH its points and each selected point's labels. -/
theorem common_incidence_profile {I J:Type*}(P:Finset I)(S:I→Finset J)(f:I→J→ℕ)
    (M N:ℕ)(hM:0<M)(hCard:∀p∈P,M≤(S p).card∧(S p).card≤2*M)
    (hf:∀p∈P,∀g∈S p,0<f p g∧f p g≤2^N):
    ∃Q⊆P,∃q≤N,∃T:I→Finset J,
      P.card≤4*(N+1)*Q.card∧
      (∀p∈Q,T p⊆S p∧(S p).card≤4*(N+1)*(T p).card∧(T p).Nonempty∧
        ∀g∈T p,2^q≤f p g∧f p g<2^(q+1)):=by
  let A:=P.biUnion fun p=>(S p).image (fun g=>(p,g))
  have hA:∀z∈A,z.1∈P∧z.2∈S z.1:=by
    intro z hz
    obtain ⟨p,hp,he⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp he
    exact ⟨hp,hg⟩
  have hEq:A.card=∑p∈P,(S p).card:=by
    unfold A
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro p hp
      exact Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)
    · intro p hp q hq hne
      rw [Function.onFun,Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨g',hg',he⟩:=Finset.mem_image.mp hz'
      exact hne (congrArg Prod.fst he).symm
  obtain ⟨q,hq,hBin⟩:=dyadic_weighted_bin A (fun z=>f z.1 z.2) (fun _=>1) N
    (fun z hz=>hf _ (hA z hz).1 _ (hA z hz).2)
  let T:=fun p=>(S p).filter fun g=>Nat.log 2 (f p g)=q
  let A':=A.filter fun z=>Nat.log 2 (f z.1 z.2)=q
  have hEq':A'.card=∑p∈P,(T p).card:=by
    have H:A'=P.biUnion fun p=>(T p).image (fun g=>(p,g)):=by
      ext z
      constructor
      · intro hz
        obtain ⟨hz,hz'⟩:=Finset.mem_filter.mp hz
        obtain ⟨p,hp⟩:=hA z hz
        exact Finset.mem_biUnion.mpr ⟨z.1,p,Finset.mem_image.mpr ⟨z.2,Finset.mem_filter.mpr ⟨hp,hz'⟩,Prod.eta z⟩⟩
      · intro hz
        obtain ⟨p,hp,hz⟩:=Finset.mem_biUnion.mp hz
        obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨g,(Finset.mem_filter.mp hg).1,rfl⟩⟩,(Finset.mem_filter.mp hg).2⟩
    rw [H,Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro p hp
      exact Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)
    · intro p hp q hq hne
      rw [Function.onFun,Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨g',hg',he⟩:=Finset.mem_image.mp hz'
      exact hne (congrArg Prod.fst he).symm
  have hSum:P.card*M≤∑p∈P,(S p).card:=by
    calc
      _=∑_p∈P,M:=by simp
      _ ≤ _:=Finset.sum_le_sum (fun p hp=>(hCard p hp).1)
  have hBin':A.card≤(N+1)*A'.card:=by
    have H:(A.card:ℝ) ≤ ((N:ℝ)+1)*A'.card:=by simpa [A'] using hBin
    exact_mod_cast H
  have hTotal:P.card*(2*M)≤(2*(N+1))*(∑p∈P,(T p).card):=by
    rw [←hEq'] 
    have HH:=hSum.trans_eq hEq.symm
    nlinarith only [HH,hBin']
  let Q:=P.filter fun p=>2*M ≤ 2*(2*(N+1))*(T p).card
  have hQ:Q⊆P:=Finset.filter_subset _ _
  have ⟨hRet,hPop⟩:=finite_popular_count P (fun p=>(T p).card) (2*M) (2*(N+1)) (by positivity) (by positivity)
    (fun p hp=>(Finset.card_le_card (Finset.filter_subset _ _)).trans (hCard p hp).2) hTotal
  refine ⟨Q,hQ,q,hq,T,?_,?_⟩
  · simpa only [show 4*(N+1)=2*(2*(N+1)) by ring] using hRet
  · intro p hp
    have H:=hPop p hp
    refine ⟨Finset.filter_subset _ _,(hCard p (hQ hp)).2.trans (by simpa only [show 4*(N+1)=2*(2*(N+1)) by ring] using H.2),Finset.card_pos.mp H.1,?_⟩
    intro g hg
    exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, (hf p (hQ hp) g (Finset.mem_filter.mp hg).1).1.ne'⟩)).mp (Finset.mem_filter.mp hg).2

end
end R339.CSWZ
