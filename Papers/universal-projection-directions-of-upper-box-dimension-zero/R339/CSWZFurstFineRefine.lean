import R339.CSWZFurstCoarseSelect
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma directionGridSpread_restrict {k m j:ℕ}{S T:Finset (Lattice (k*m))}{γ C:ℝ}(hC:0≤C)
    (hT:T⊆S)(A:ℝ)(hA:0≤A)(hCard:(S.card:ℝ)≤A*T.card)(hS:directionGridSpread j S γ C):
    directionGridSpread j T γ (A*C):=by
  intro U hU l hSing
  refine (hS U (hU.trans hT) l hSing).trans ?_
  exact (mul_le_mul_of_nonneg_left hCard (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))).trans_eq (by ring)

def fineCommonSize (M A:ℕ):ℕ:=max 1 (M/(2*A))

lemma fineCommonSize_pos (M A:ℕ):0<fineCommonSize M A:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
lemma fineCommonSize_lower (M A:ℕ)(hA:0<A):M≤4*A*fineCommonSize M A:=by
  have H:=Nat.div_add_mod M (2*A)
  have Hrem:=Nat.mod_lt M (show 0<2*A by positivity)
  have H1:M/(2*A)≤fineCommonSize M A:=le_max_right _ _
  have H2:1≤fineCommonSize M A:=le_max_left _ _
  have H3:=Nat.mul_le_mul_left (2*A) H1
  have H4:=Nat.mul_le_mul_left (2*A) H2
  nlinarith only [H,Hrem,H3,H4]
lemma fineCommonSize_le {M A Z:ℕ}(hZ:0<Z)(H:M≤2*A*Z):fineCommonSize M A≤Z:=
  max_le (Nat.succ_le_of_lt hZ) (Nat.div_le_of_le_mul H)

/-- Original fine shadings restricted to an almost-cover coarse
family. Every selected point has the SAME positive shading size,
and the point and shading losses are separately explicit. -/
theorem actual_furst_fine_refine {k m j n:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (T:Finset (Lattice (k*m)))(M H A:ℕ)(hM:0<M)(hA:0<A)
    (hS:∀p∈P,(S p).card=M)
    (hH:∀g∈T,H≤∑p∈P,((S p).filter fun v=>directionParent j n v=g).card)
    (hRet:P.card*M≤A*H*T.card):
    ∃Q⊆P,∃S':Param (k+m)→Finset (Lattice (k*m)),
    P.card≤2*A*Q.card∧(∀p∈Q,S' p⊆S p∧(S' p).card=fineCommonSize M A∧∀g∈S' p,directionParent j n g∈T):=by
  let U:=fun p=>(S p).filter fun g=>directionParent j n g∈T
  have hSum:∑p∈P,(U p).card=∑g∈T,∑p∈P,((S p).filter fun v=>directionParent j n v=g).card:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.card_eq_sum_card_fiberwise (fun g hg=>(Finset.mem_filter.mp hg).2 : ∀g∈U p,directionParent j n g∈T)]
    apply Finset.sum_congr rfl
    intro g hg
    congr 1
    ext v
    simp [U,hg]
    aesop
  have hLow:H*T.card≤∑p∈P,(U p).card:=by
    rw [hSum,mul_comm]
    calc
      _=∑_g∈T,H:=by simp
      _ ≤ _:=Finset.sum_le_sum hH
  have hTot:P.card*M≤A*∑p∈P,(U p).card:=hRet.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hLow)
  let Q:=P.filter fun p=>M≤2*A*(U p).card
  have hQP:Q⊆P:=Finset.filter_subset _ _
  obtain ⟨hQ,hQC⟩:=finite_popular_count P (fun p=>(U p).card) M A hM hA
    (fun p hp=>(Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (hS p hp)) hTot
  have hChoose:∀p:Param (k+m),∃W:Finset (Lattice (k*m)),p∈Q→W⊆U p∧W.card=fineCommonSize M A:=by
    intro p
    by_cases hp:p∈Q
    · have H:=hQC p hp
      obtain ⟨W,hW,hC⟩:=Finset.exists_subset_card_eq (fineCommonSize_le H.1 H.2)
      exact ⟨W,fun _=>⟨hW,hC⟩⟩
    · exact ⟨∅,fun h=>(hp h).elim⟩
  choose W hW using hChoose
  refine ⟨Q,hQP,W,hQ,?_⟩
  intro p hp
  exact ⟨(hW p hp).1.trans (Finset.filter_subset _ _),(hW p hp).2,fun g hg=>(Finset.mem_filter.mp ((hW p hp).1 hg)).2⟩

/-- On every local point fiber select balanced zoomed shadings
with exact cardinal Mzoom and multiplicity Hzoom. No assumption
of a product shading or common direction family. -/
theorem actual_furst_zoom_shadings {k m j n:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (M N:ℕ)(hM:0<M)(hN:M≤2^N)(hS:∀p∈P,(S p).card=M):
    ∃Q⊆P,∃T:Param (k+m)→Finset (Lattice (k*m)),∃Mzoom Hzoom:ℕ,0<Mzoom∧0<Hzoom∧
      P.card≤(N+1)^2*Q.card∧M≤4*(N+1)*Hzoom*Mzoom∧
      (∀p∈Q,T p⊆(S p).image (directionParent j n)∧(T p).card=Mzoom∧
        ∀g∈T p,Hzoom≤((S p).filter fun v=>directionParent j n v=g).card):=by
  obtain ⟨Q,hQ,U,a,ha,b,hb,hRet,hU⟩:=balance_shading_family P S (directionParent j n) N
    (fun p hp=>⟨Finset.card_pos.mp (by rw [hS p hp];exact hM),(hS p hp).trans_le hN⟩)
  have hDE:(fun a b:Lattice (k*m)=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Lattice (k*m))):=Subsingleton.elim _ _
  rw [hDE] at hU
  let T:=fun p=>(U p).image (directionParent j n)
  let Mzoom:=2^b
  let Hzoom:=2^a
  have hProf:∀p∈Q,∀g∈T p,((U p).filter fun v=>directionParent j n v=g).card=Hzoom:=by
    intro p hp g hg
    have H:=(hU p hp).2.2.1 g hg
    have hPred:(fun v:Lattice (k*m)=>Classical.propDecidable (directionParent j n v=g))=(inferInstance:DecidablePred (fun v:Lattice (k*m)=>directionParent j n v=g)):=Subsingleton.elim _ _
    rw [hPred] at H
    exact H
  by_cases hQN:Q.Nonempty
  · obtain ⟨p0,hp0⟩:=hQN
    have hCount:∀p∈Q,(U p).card=(T p).card*Hzoom:=by
      intro p hp
      rw [Finset.card_eq_sum_card_fiberwise (fun x hx=>Finset.mem_image_of_mem (directionParent j n) hx)]
      calc
        _=∑_g∈T p,Hzoom:=Finset.sum_congr rfl (hProf p hp)
        _=_:=by simp
    have hCard:∀p∈Q,(T p).card=Mzoom:=by
      intro p hp
      have H':=(hCount p hp).symm.trans (hU p hp).2.1
      unfold Hzoom Mzoom at *
      exact Nat.eq_of_mul_eq_mul_right (by positivity) (H'.trans (Nat.mul_comm _ _))
    have hR:= (hU p0 hp0).2.2.2
    rw [hS p0 (hQ hp0),(hU p0 hp0).2.1] at hR
    refine ⟨Q,hQ,T,Mzoom,Hzoom,by positivity,by positivity,hRet,?_,?_⟩
    · exact hR.trans_eq (by unfold Hzoom Mzoom;ring)
    · intro p hp
      refine ⟨Finset.image_subset_image (hU p hp).1,hCard p hp,?_⟩
      intro g hg
      exact (hProf p hp g hg).ge.trans (Finset.card_le_card (Finset.filter_subset_filter (fun v=>directionParent j n v=g) (hU p hp).1))
  · have hPQ:P=∅:=by
      have he:=Finset.not_nonempty_iff_eq_empty.mp hQN
      rw [he,Finset.card_empty,mul_zero] at hRet
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hRet)
    refine ⟨∅,Finset.empty_subset _,fun _=>∅,M,1,hM,by norm_num,by simp [hPQ],?_,by simp⟩
    nlinarith [Nat.zero_le N]

end
end R339.CSWZ
