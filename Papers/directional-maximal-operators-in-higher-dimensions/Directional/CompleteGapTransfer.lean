import Directional.CompleteGapCore
namespace Directional
open Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 1800000

lemma boundedReal_mono {S T:Set ℝ} (hT:BoundedReal T) (hST:S⊆T):BoundedReal S:=by
  obtain ⟨M,hM⟩:=hT
  exact ⟨M,fun x hx=>hM x (hST hx)⟩

lemma gapCover_zero_of_encard {S:Set ℝ} {K:ℕ} (h:S.encard ≤ (K:ℕ∞)):GapCover 0 K S:=by
  classical
  obtain ⟨hF,hK⟩:=encard_le_coe_iff_finite_ncard_le.mp h
  letI:=hF.fintype
  have hcard:Fintype.card S ≤ K:=by
    rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact hK
  let f:S↪Fin K:=(Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hcard)
  let P:Fin K→Set ℝ:=fun i=>{x|∃ s:S,x=s.val∧f s=i}
  refine ⟨P,fun i=>?_,?_⟩
  · rintro x ⟨s,rfl,hs⟩ y ⟨t,rfl,ht⟩
    exact congrArg Subtype.val (f.injective (hs.trans ht.symm))
  · intro x hx
    exact mem_iUnion.mpr ⟨f ⟨x,hx⟩,⟨⟨x,hx⟩,rfl,rfl⟩⟩

/-- The same finite number of lower-level colors may be glued across
all actual disjoint complete gaps, including the infinite tail. -/
lemma gapCover_glue {q K:ℕ} {S:Set ℝ} {a b:ℝ} {side:Bool} (hb:0<b)
    (hs:S⊆strictSide a b side) (hn:∀ x∈S,∀ j:ℕ,|x-a|≠geoRadius b j)
    (hG:∀ j:ℕ,GapCover q K (S∩geoGap a b side j)):
    GapCover (q+1) K S:=by
  classical
  choose P hP hCover using hG
  let Q:Fin K→Set ℝ:=fun i=>⋃ j:ℕ,(P j i∩S)∩geoGap a b side j
  refine ⟨Q,?_,?_⟩
  · intro i
    have hQS:Q i⊆S:=by
      intro x hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      exact hj.1.2
    refine ⟨a,b,side,hb,hQS.trans hs,fun x hx=>hn x (hQS hx),fun j=>?_⟩
    apply gapClass_mono (hP j i)
    intro x hx
    obtain ⟨k,hk⟩:=mem_iUnion.mp hx.1
    have he:=geoGap_disjoint hb hx.2 hk.2
    rw [he]
    exact hk.1.1
  · intro x hx
    obtain ⟨j,hj⟩:=geoGap_exists hb (hs hx) (hn _ hx)
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hCover j ⟨hx,hj⟩)
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,⟨⟨hi,hx⟩,hj⟩⟩⟩

def gapBound:ℕ→ℕ→ℕ
  | 0,K=>K
  | q+1,K=>K*(2*gapBound q (6*K)+1)

/-- Literal annular-to-complete-gap direction (source lem:ann).
All resulting division sequences are one-sided, exact ratio 1/2,
with forbidden coincidences removed by countability. Bounds remain
uniform in sets and centers, including unbounded original families
by restricting to their arbitrary bounded subsets. -/
theorem annOrder_complete_gap (q K:ℕ) {S:Set ℝ} (hS:AnnOrder q K S)
    (hB:BoundedReal S):GapCover q (gapBound q K) S:=by
  induction q generalizing K S with
  |zero=>exact gapCover_zero_of_encard hS
  |succ q ih=>
    classical
    obtain ⟨P,a,hSP,hP⟩:=hS
    let U:Fin K→Set ℝ:=fun i=>P i∩S
    have hU:S⊆⋃ i,U i:=by
      intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hSP hx)
      exact mem_iUnion.mpr ⟨i,hi,hx⟩
    have huCount:∀ i,(U i).Countable:=fun i=>(annOrder_countable (q+1) K
      (show AnnOrder (q+1) K S from ⟨P,a,hSP,hP⟩)).mono inter_subset_right
    have huB:∀ i,BoundedReal (U i):=fun _=>boundedReal_mono hB inter_subset_right
    have hG:∀ i:Fin K,GapCover (q+1) (2*gapBound q (6*K)+1) (U i):=by
      intro i
      obtain ⟨b,hb,hbR,hn⟩:=choose_radius_avoiding (huCount i) (huB i) (a i)
      let V:Bool→Set ℝ:=fun side=>U i∩oneSide (a i) side
      have hV:∀ side:Bool,GapCover (q+1) (gapBound q (6*K)) (V side):=by
        intro side
        have hVstrict:V side⊆strictSide (a i) b side:=fun _ hx=>⟨hx.2,hbR _ hx.1⟩
        apply gapCover_glue hb hVstrict (fun x hx=>hn _ hx.1)
        intro j
        let r:=geoRadius b (j+1)
        have hr:0 < r:=radius_pos hb _
        obtain ⟨k,hk⟩:=annulus_band_six (a i) r hr
        let F:Fin 6→Set ℝ:=fun l=>P i∩annulus (a i) (k l)
        have H:=annOrder_finiteUnion q K 6 F (fun l=>hP i (k l))
        apply ih (K:=6*K) (annOrder_monoSet H ?_) (boundedReal_mono (huB i) (inter_subset_left.trans inter_subset_left))
        intro x hx
        have hdist:r ≤ |x-a i| ∧ |x-a i| ≤ 16*r:=by
          refine ⟨hx.2.2.1.le,?_⟩
          have Hx:=hx.2.2.2
          dsimp [r]
          rw [radius_succ]
          have Hpos:=radius_pos hb j
          linarith
        obtain ⟨l,hl⟩:=mem_iUnion.mp (hk hdist)
        exact mem_iUnion.mpr ⟨l,hx.1.1.1,hl⟩
      have hcenter:GapCover (q+1) 1 ({a i}:Set ℝ):=gapCover_one (gapClass_singleton _ _)
      have H:=gapCover_union (gapCover_union (hV false) (hV true)) hcenter
      rw [←two_mul] at H
      apply gapCover_mono H
      intro x hx
      rcases lt_trichotomy x (a i) with h|h|h
      · exact Or.inl (Or.inl ⟨hx,by change 0<(x-a i)*(-1);linarith⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨hx,by change 0<(x-a i)*1;linarith⟩)
    exact gapCover_mono (gapCover_finiteUnion (q+1) _ K U hG) hU

end
end Directional
