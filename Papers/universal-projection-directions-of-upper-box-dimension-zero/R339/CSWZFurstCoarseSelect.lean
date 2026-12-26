import R339.CSWZFurstPopular
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def pointFiber {d:ℕ}(n:ℕ)(P:Finset (Param d))(q:Param d):Finset (Param d):=P.filter fun p=>snap (dyScale n) p=q

def coarsePoints {d:ℕ}(n:ℕ)(P:Finset (Param d)):Finset (Param d):=P.image (snap (dyScale n))

lemma pointFiber_nonempty {d n:ℕ}{P:Finset (Param d)}{q:Param d}(hq:q∈coarsePoints n P):
    (pointFiber n P q).Nonempty:=by
  obtain ⟨p,hp,h⟩:=Finset.mem_image.mp hq
  exact ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩⟩
lemma pointFiber_card_sum {d n:ℕ}(P:Finset (Param d)):
    ∑q∈coarsePoints n P,(pointFiber n P q).card=P.card:=
  (Finset.card_eq_sum_card_fiberwise (fun p hp=>Finset.mem_image_of_mem _ hp)).symm

lemma count_shadings_upper {k m:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))(n:ℕ):
    (affineGridFamily n P S).card≤∑p∈P,(S p).card:=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun p hp=>Finset.card_image_le))

/-- Coarse direction selection from the original affine incidences,
all with common dyadic occupancy and common two-level shading
profile. Constants are explicit polynomials in N. This is the
coarse half of source I Proposition 5.1. -/
theorem actual_furst_coarse_select {k m j n a:ℕ}(hn:n≤j)(ha:a≤n)
    (P:Finset (Param (k+m)))(hBox:∀p∈P,p∈unitCube (k+m))
    (S:Param (k+m)→Finset (Lattice (k*m)))(M N:ℕ)(hM:0<M)
    (hS:∀p∈P,(S p).card=M)(hDir:∀p∈P,∀g∈S p,∀v,|gridCenter (dyScale j) g v|≤1)
    (hN:P.card*M≤2^N):
    ∃Q⊆coarsePoints n P,∃T:Param (k+m)→Finset (Lattice (k*m)),∃H:Param (k+m)→ℕ,
    ∃Mc L Oc:ℕ,0<Mc∧0<L∧0<Oc∧
      (coarsePoints n P).card≤4*(N+1)^4*Q.card∧
      (∀q∈Q,0<H q∧(T q).card=Mc∧
        (∀g∈T q,H q≤∑p∈pointFiber n P q,((S p).filter fun v=>directionParent j n v=g).card)∧
        (pointFiber n P q).card*M≤32*(N+1)^3*H q*Mc∧
        (∀g∈(T q).image (directionParent n a),((T q).filter fun v=>directionParent n a v=g).card=L)∧
        (∀g∈T q,Oc≤affineNeighborhoodCount j n (2*m+2:ℕ) (affineGridFamily j P S) (affinePairCode n q g)∧
                 affineNeighborhoodCount j n (2*m+2:ℕ) (affineGridFamily j P S) (affinePairCode n q g)<2*Oc)∧
        (∀g∈T q,∃p∈pointFiber n P q,∃v∈S p,directionParent j n v=g)):=by
  have hDE:(fun a b:Lattice (k*m)=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Lattice (k*m))):=Subsingleton.elim _ _
  let B:=coarsePoints n P
  let R:=fun q=>pointFiber n P q
  let f:=directionParent (d:=k*m) j n
  have hRS:∀q∈B,R q⊆P:=fun _ _=>Finset.filter_subset _ _
  have hCount:∀q∈B,∑p∈R q,(S p).card=(R q).card*M:=by
    intro q hq
    rw [Finset.sum_congr rfl (fun p hp=>hS p (hRS q hq hp))]
    simp
  have hBound:∀q∈B,∑p∈R q,(S p).card≤2^N:=fun q hq=>(hCount q hq).trans_le ((Nat.mul_le_mul_right M (Finset.card_le_card (hRS q hq))).trans hN)
  have hChoice:∀q:Param (k+m),∃T0:Finset (Lattice (k*m)),∃H:ℕ,q∈B→
      T0⊆((R q).biUnion S).image f∧0<H∧(∀g∈T0,H≤∑p∈R q,((S p).filter fun v=>f v=g).card)∧
      (R q).card*M≤2*(N+1)*H*T0.card:=by
    intro q
    by_cases hq:q∈B
    · obtain ⟨T0,hT0,r,hr,hProf,hMass⟩:=actual_almost_cover (R q) S f N (hBound q hq)
      rw [hDE] at hT0
      refine ⟨T0,2^r,fun _=>⟨hT0,by positivity,?_,?_⟩⟩
      · intro g hg
        have H:=(hProf g hg).1
        dsimp only at H
        have hPred:(fun v:Lattice (k*m)=>Classical.propDecidable (f v=g))=(inferInstance:DecidablePred (fun v:Lattice (k*m)=>f v=g)):=Subsingleton.elim _ _
        rw [hPred] at H
        exact H
      · have H:(∑p∈R q,(S p).card:ℝ)=(R q).card*M:=by
          rw [←Nat.cast_sum,hCount q hq,Nat.cast_mul]
        rw [H] at hMass
        exact_mod_cast hMass
    · exact ⟨∅,1,fun h=>(hq h).elim⟩
  choose T0 H hT0 using hChoice
  have hT0card:∀q∈B,0<(T0 q).card∧(T0 q).card≤2^N:=by
    intro q hq
    have H1:0<(R q).card:=(pointFiber_nonempty hq).card_pos
    have H2:= (hT0 q hq).2.2.2
    refine ⟨?_,?_⟩
    · by_cases he:(T0 q).card=0
      · rw [he,mul_zero] at H2
        exact False.elim ((Nat.not_le_of_lt (Nat.mul_pos H1 hM)) H2)
      · exact Nat.pos_of_ne_zero he
    · exact (Finset.card_le_card (hT0 q hq).1).trans (Finset.card_image_le.trans (Finset.card_biUnion_le.trans (hBound q hq)))
  obtain ⟨r,hr,hB0⟩:=dyadic_weighted_bin B (fun q=>(T0 q).card) (fun _=>1) N hT0card
  let B0:=B.filter fun q=>Nat.log 2 (T0 q).card=r
  have hB0B:B0⊆B:=Finset.filter_subset _ _
  have hRet0:B.card≤(N+1)*B0.card:=by
    have H:(B.card:ℝ)≤((N:ℝ)+1)*B0.card:=by simpa [B0] using hB0
    exact_mod_cast H
  have hProf0:∀q∈B0,2^r≤(T0 q).card∧(T0 q).card≤2*2^r:=by
    intro q hq
    obtain ⟨h1,h2⟩:=(Nat.log_eq_iff (Or.inr ⟨by norm_num,(hT0card q (hB0B hq)).1.ne'⟩)).mp (Finset.mem_filter.mp hq).2
    exact ⟨h1,by rw [pow_succ] at h2;exact h2.le.trans_eq (Nat.mul_comm _ _)⟩
  let F:=affineGridFamily j P S
  let occ:=fun (q:Param (k+m)) (g:Lattice (k*m))=>affineNeighborhoodCount j n (2*m+2:ℕ) F (affinePairCode n q g)
  have hOcc:∀q∈B0,∀g∈T0 q,0<occ q g∧occ q g≤2^N:=by
    intro q hq g hg
    obtain ⟨v,hv,hvg⟩:=Finset.mem_image.mp ((hT0 q (hB0B hq)).1 hg)
    obtain ⟨p,hp,hvp⟩:=Finset.mem_biUnion.mp hv
    have hpP:=hRS q (hB0B hq) hp
    have H:=affine_parent_near hn p (hBox p hpP) v (hDir p hpP v hvp)
    have H':snap (dyScale n) p=q:=(Finset.mem_filter.mp hp).2
    change directionParent j n v=g at hvg
    rw [H',hvg] at H
    have hMem:affinePairCode j p v∈F:=affineGridFamily_mem.mpr ⟨p,hpP,v,hvp,rfl⟩
    refine ⟨Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨hMem,H⟩⟩,?_⟩
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ((count_shadings_upper P S j).trans ?_)
    rw [Finset.sum_congr rfl hS]
    simpa using hN
  obtain ⟨B1,hB1,q,hq,T1,hRet1,hT1⟩:=common_incidence_profile B0 T0 occ (2^r) N (by positivity) hProf0 hOcc
  have hT1N:∀p∈B1,(T1 p).Nonempty∧(T1 p).card≤2^N:=fun p hp=>⟨(hT1 p hp).2.2.1,
    (Finset.card_le_card (hT1 p hp).1).trans (hT0card p (hB0B (hB1 hp))).2⟩
  obtain ⟨Q,hQ,T,x,hx,y,hy,hRet2,hT⟩:=balance_shading_family B1 T1 (directionParent n a) N hT1N
  rw [hDE] at hT
  let Mc:=2^x*2^y
  let L:=2^x
  let Oc:=2^q
  have hQB:Q⊆B:=hQ.trans (hB1.trans hB0B)
  refine ⟨Q,hQB,T,H,Mc,L,Oc,by positivity,by positivity,by positivity,?_,?_⟩
  · have H:=hRet0.trans (Nat.mul_le_mul_left _ (hRet1.trans (Nat.mul_le_mul_left _ hRet2)))
    exact H.trans_eq (by ring)
  · intro p hp
    have hpB1:=hQ hp
    have hTsub: T p⊆T0 p:=(hT p hp).1.trans (hT1 p hpB1).1
    have hRetT:(T0 p).card≤16*(N+1)^2*Mc:=by
      have H:=(hT1 p hpB1).2.1.trans (Nat.mul_le_mul_left _ (hT p hp).2.2.2)
      rw [(hT p hp).2.1] at H
      exact H.trans_eq (by unfold Mc;ring)
    refine ⟨(hT0 p (hQB hp)).2.1,(hT p hp).2.1,fun g hg=>(hT0 p (hQB hp)).2.2.1 g (hTsub hg),?_,?_,?_,?_⟩
    · have H:=(hT0 p (hQB hp)).2.2.2.trans (Nat.mul_le_mul_left _ hRetT)
      exact H.trans_eq (by ring)
    · intro g hg
      have H:=(hT p hp).2.2.1 g hg
      have hPred:(fun v:Lattice (k*m)=>Classical.propDecidable (directionParent n a v=g))=(inferInstance:DecidablePred (fun v:Lattice (k*m)=>directionParent n a v=g)):=Subsingleton.elim _ _
      rw [hPred] at H
      exact H
    · intro g hg
      obtain ⟨h1,h2⟩:=(hT1 p hpB1).2.2.2 g ((hT p hp).1 hg)
      exact ⟨h1,by unfold Oc;rw [pow_succ] at h2; exact h2.trans_le (Nat.mul_comm _ _).le⟩
    · intro g hg
      obtain ⟨v,hv,hvg⟩:=Finset.mem_image.mp ((hT0 p (hQB hp)).1 (hTsub hg))
      obtain ⟨z,hz,hvz⟩:=Finset.mem_biUnion.mp hv
      exact ⟨z,hz,v,hvz,hvg⟩

end
end R339.CSWZ
