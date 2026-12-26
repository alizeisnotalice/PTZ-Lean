import R339.CSWZRankDeficitBudget
import R339.CSWZUniformCollapse
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def collapsedRank (A:Finset ℕ)(r:ℕ→ℕ):ℕ→ℕ:=fun i=>if i∈A then 0 else r i
def collapsedBranch (A:Finset ℕ)(R:ℕ→ℕ):ℕ→ℕ:=fun i=>if i∈A then 1 else R i

lemma rankTree_parent_data {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(hPg:GridPoints (baseScale L (n+1)) P)(h:rankTreeData b L (n+1) P r R):
    rankTreeData b L n (cubeParent L n P) r R:=by
  refine ⟨(cubeUniform_levels hPg h.1).1 n (Nat.le_succ n),?_⟩
  intro i hi
  obtain ⟨h1,h2,h3,h4,H⟩:=h.2 i (by omega)
  refine ⟨h1,h2,h3,h4,?_⟩
  rw [cubeParent_nested hi.le]
  intro u hu
  obtain ⟨hCard,hGeom⟩:=H u hu
  rw [cubeParent_nested (by omega:i+1≤n)]
  refine ⟨hCard,?_⟩
  unfold rankChildGeometry at hGeom ⊢
  rwa [cubeParent_nested (by omega:i+1≤n)]

lemma rankChildGeometry_singleton {d L i:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P:Finset (Param d))(u:Param d)
    (h: (cubeChildren L i (cubeParent L (i+1) P) u).card=1):
    rankChildGeometry b L i P u 0:=by
  obtain ⟨x,hx⟩:=Finset.card_eq_one.mp h
  unfold rankChildGeometry
  rw [hx]
  refine ⟨⟨⊥,by simp,framePoint b x,?_⟩,?_⟩
  · intro y hy
    have he:y=x:=Finset.mem_singleton.mp hy
    subst y
    refine ⟨0,?_⟩
    simp
    exact mul_nonneg (by positivity) (baseScale_pos L (i+1)).le
  · intro W hW
    omega

/-- Collapse any actual collection of prescribed branching
levels. Retained parents have the identical original children
at every other level; collapsed levels have rank zero and one
child. Precise loss: original alphabet cardinal to the number
of collapsed levels. No new rank claim is assumed. -/
theorem rankTree_collapse {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(A:Finset ℕ)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(hPg:GridPoints (baseScale L n) P)
    (h:rankTreeData b L n P r R):
    ∃Q⊆P,rankTreeData b L n Q (collapsedRank A r) (collapsedBranch A R)∧
      P.card≤((2^L)^d)^((A.filter fun i=>i<n).card)*Q.card:=by
  induction n generalizing P r R with
  |zero=>
    refine ⟨P,Finset.Subset.refl _,⟨h.1,by simp⟩,?_⟩
    simp
  |succ n ih=>
    let Ppar:=cubeParent L n P
    have hParG:GridPoints (baseScale L n) Ppar:=cubeParent_grid L n P
    have hPar:=rankTree_parent_data b hPg h
    obtain ⟨U,hU,hUData,hLoss⟩:=ih hParG hPar
    have hnU:U.Nonempty:=cubeUniform_nonempty hUData.1
    have hUn:∀v∈U, v∈Ppar:=fun _ hv=>hU hv
    have hTop:∀v∈Ppar,(cubeChildren L n P v).card=R n∧rankChildGeometry b L n P v (r n):=by
      intro v hv
      have H:=((h.2 n (Nat.lt_succ_self n)).2.2.2.2 v hv).1
      rw [cubeParent_id hPg] at H
      exact ⟨H,((h.2 n (Nat.lt_succ_self n)).2.2.2.2 v hv).2⟩
    let R0:=collapsedBranch A R n
    have hR0:0<R0:=by
      unfold R0 collapsedBranch
      split
      · norm_num
      · exact (h.2 n (Nat.lt_succ_self n)).2.1
    have hChoose:∀v:Param d,∃F:Finset (Param d),v∈U→
        F⊆cubeChildren L n P v∧F.card=R0∧(n∉A→F=cubeChildren L n P v):=by
      intro v
      by_cases hv:v∈U
      · by_cases hA:n∈A
        · have H: (cubeChildren L n P v).Nonempty:=Finset.card_pos.mp ((hTop v (hU hv)).1.symm ▸ (h.2 n (Nat.lt_succ_self n)).2.1)
          obtain ⟨x,hx⟩:=H
          exact ⟨{x},fun _=>⟨Finset.singleton_subset_iff.mpr hx,by simp [R0,collapsedBranch,hA],fun H=>(H hA).elim⟩⟩
        · exact ⟨cubeChildren L n P v,fun _=>⟨Finset.Subset.refl _,by rw [(hTop v (hU hv)).1];simp [R0,collapsedBranch,hA],fun _=>rfl⟩⟩
      · exact ⟨∅,fun H=>(hv H).elim⟩
    choose F hF using hChoose
    let Q:=U.biUnion F
    have hQ:Q⊆P:=by
      intro x hx
      obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp ((hF v hv).1 hx)).1
    have hQg:GridPoints (baseScale L (n+1)) Q:=gridPoint_subset hPg hQ
    have hParent:cubeParent L n Q=U:=by
      ext v
      constructor
      · intro hv
        obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
        obtain ⟨u,hu,hxF⟩:=Finset.mem_biUnion.mp hx
        rw [(Finset.mem_filter.mp ((hF u hu).1 hxF)).2]
        exact hu
      · intro hv
        obtain ⟨x,hx⟩:=Finset.card_pos.mp (by rw [(hF v hv).2.1];exact hR0)
        exact Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨v,hv,hx⟩,(Finset.mem_filter.mp ((hF v hv).1 hx)).2⟩
    have hFib:∀v∈U,cubeChildren L n Q v=F v:=by
      intro v hv
      ext x
      constructor
      · intro hx
        obtain ⟨hxQ,hxv⟩:=Finset.mem_filter.mp hx
        obtain ⟨u,hu,hxF⟩:=Finset.mem_biUnion.mp hxQ
        have he:snap (baseScale L n) x=u:=(Finset.mem_filter.mp ((hF u hu).1 hxF)).2
        rwa [←hxv,he]
      · intro hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hx⟩,(Finset.mem_filter.mp ((hF v hv).1 hx)).2⟩
    have hQU:CubeUniform L (n+1) Q:=⟨R0,hR0,hParent.symm ▸ hUData.1,
      fun v hv=>by rw [hFib v (hParent ▸ hv),(hF v (hParent ▸ hv)).2.1]⟩
    have hQD:rankTreeData b L (n+1) Q (collapsedRank A r) (collapsedBranch A R):=by
      refine ⟨hQU,?_⟩
      intro i hi
      by_cases hin:i=n
      · subst i
        have hChild:∀v∈cubeParent L n Q,(cubeChildren L n (cubeParent L (n+1) Q) v).card=R0:=by
          rw [cubeParent_id hQg,hParent]
          intro v hv
          rw [hFib v hv,(hF v hv).2.1]
        by_cases hA:n∈A
        · have hc:(2^L:ℕ)^d≥1:=Nat.succ_le_of_lt (by positivity)
          have hc':digitRankConstant d≥1:=Nat.succ_le_of_lt (digitRankConst_pos d)
          refine ⟨by simp [collapsedRank,hA],hR0,?_,?_,?_⟩
          · simpa [collapsedBranch,hA] using hc
          · simpa [collapsedBranch,collapsedRank,hA] using hc'
          · intro u hu
            exact ⟨hChild u hu,by
              rw [collapsedRank,if_pos hA]
              apply rankChildGeometry_singleton
              rw [hChild u hu]
              simp [R0,collapsedBranch,hA]⟩
        · obtain ⟨hr0,HR,H1,H2,_⟩:=h.2 n (Nat.lt_succ_self n)
          refine ⟨by simpa [collapsedRank,hA] using hr0,hR0,by simpa [collapsedBranch,hA] using H1,
            by simpa [collapsedBranch,collapsedRank,hA] using H2,?_⟩
          intro v hv
          have hv':v∈U:=hParent ▸ hv
          have hReal:cubeChildren L n (cubeParent L (n+1) Q) v=cubeChildren L n (cubeParent L (n+1) P) v:=by
            rw [cubeParent_id hPg,cubeParent_id hQg,hFib v hv',(hF v hv').2.2 hA]
          refine ⟨hChild v hv,?_⟩
          rw [collapsedRank,if_neg hA]
          have H:rankChildGeometry b L n P v (r n):=(hTop v (hU hv')).2
          unfold rankChildGeometry at H ⊢
          rwa [hReal]
      · have hi':i<n:=by omega
        obtain ⟨H1,H2,H3,H4,H⟩:=hUData.2 i hi'
        refine ⟨H1,H2,H3,H4,?_⟩
        rw [←hParent,cubeParent_nested hi'.le] at H
        intro u hu
        have H':=H u hu
        rw [cubeParent_nested (by omega:i+1≤n)] at H'
        refine ⟨H'.1,?_⟩
        unfold rankChildGeometry at H' ⊢
        rw [cubeParent_nested (by omega:i+1≤n)] at H'
        exact H'.2
    have hCardP:P.card=Ppar.card*R n:=by
      rw [←cubeParent_id hPg]
      exact cube_rankTree_step_card b h (Nat.lt_succ_self n)
    have hCardQ:Q.card=U.card*R0:=by
      rw [←cubeParent_id hQg,cube_rankTree_step_card b hQD (Nat.lt_succ_self n),hParent]
    refine ⟨Q,hQ,hQD,?_⟩
    rw [hCardP,hCardQ,collapse_count_step]
    by_cases hA:n∈A
    · rw [if_pos hA,pow_succ,show R0=1 from by simp [R0,collapsedBranch,hA]]
      exact (Nat.mul_le_mul hLoss (h.2 n (Nat.lt_succ_self n)).2.2.1).trans_eq (by ring)
    · rw [if_neg hA,Nat.add_zero,show R0=R n from by simp [R0,collapsedBranch,hA]]
      exact (Nat.mul_le_mul_right _ hLoss).trans_eq (by ring)

end
end R339.CSWZ
