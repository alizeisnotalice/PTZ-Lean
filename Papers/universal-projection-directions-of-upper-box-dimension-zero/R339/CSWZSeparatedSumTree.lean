import R339.CSWZRankTreeExtraction
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def sumPairPoint {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(p:Param d×Param d):E:=
  framePoint b p.1+framePoint b p.2
def sumPairParent {d:ℕ}(L i:ℕ)(p:Param d×Param d):Param d×Param d:=
  (snap (baseScale L i) p.1,snap (baseScale L i) p.2)
def sumPairLevels {d:ℕ}(L i:ℕ)(P Q:Finset (Param d)):Finset (Param d×Param d):=
  cubeParent L i P×ˢcubeParent L i Q
def sumPairChildren {d:ℕ}(L i:ℕ)(P Q:Finset (Param d))(p:Param d×Param d):Finset (Param d×Param d):=
  cubeChildren L i (cubeParent L (i+1) P) p.1×ˢcubeChildren L i (cubeParent L (i+1) Q) p.2

lemma sumPairParent_nested {d L i j:ℕ}(hij:i≤j)(p:Param d×Param d):
    sumPairParent L i (sumPairParent L j p)=sumPairParent L i p:=by
  exact Prod.ext (snap_base_nested hij p.1) (snap_base_nested hij p.2)

lemma framePoint_snap_dist {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(x:Param d):
    ‖framePoint b x-framePoint b (snap (baseScale L i) x)‖≤(d:ℝ)*baseScale L i:=by
  apply orthGrid_same_cell_norm b (fun _=>0) (baseScale_pos L i)
  change rankCode b L i (framePoint b x)=rankCode b L i (framePoint b (snap (baseScale L i) x))
  rw [rankCode_framePoint,rankCode_framePoint,snap,R339.Frostman.gridIndex_center (baseScale_pos L i)]

lemma sumPairPoint_parent_dist {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(p:Param d×Param d):
    ‖sumPairPoint b p-sumPairPoint b (sumPairParent L i p)‖≤(2*(d:ℝ))*baseScale L i:=by
  unfold sumPairPoint sumPairParent
  rw [show framePoint b p.1+framePoint b p.2-(framePoint b (snap (baseScale L i) p.1)+framePoint b (snap (baseScale L i) p.2))=
    (framePoint b p.1-framePoint b (snap (baseScale L i) p.1))+(framePoint b p.2-framePoint b (snap (baseScale L i) p.2)) by abel]
  exact (norm_add_le _ _).trans (by linarith [framePoint_snap_dist b L i p.1,framePoint_snap_dist b L i p.2])

lemma sumPairChildren_mem {d L i:ℕ}{P Q:Finset (Param d)}{p z:Param d×Param d}
    (hz:z∈sumPairChildren L i P Q p):
    z∈sumPairLevels L (i+1) P Q∧sumPairParent L i z=p:=by
  obtain ⟨h1,h2⟩:=Finset.mem_product.mp hz
  exact ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1,(Finset.mem_filter.mp h2).1⟩,
    Prod.ext (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2⟩

lemma sumPair_self {d L i:ℕ}{P Q:Finset (Param d)}{p:Param d×Param d}(hp:p∈sumPairLevels L i P Q):
    sumPairParent L i p=p:=by
  obtain ⟨h1,h2⟩:=Finset.mem_product.mp hp
  exact Prod.ext (snap_id_grid (baseScale_pos L i) _ (cubeParent_grid L i P _ h1))
    (snap_id_grid (baseScale_pos L i) _ (cubeParent_grid L i Q _ h2))

def hierarchicalSep {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L j:ℕ)(F:Finset (Param d×Param d)):Prop:=
  ∀p∈F,∀z∈F,p≠z→∃i≤j,(4*(d:ℝ))*baseScale L i<
    ‖sumPairPoint b (sumPairParent L i p)-sumPairPoint b (sumPairParent L i z)‖

lemma hierarchicalSep_sum_injective {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L j:ℕ)(F:Finset (Param d×Param d))
    (h:hierarchicalSep b L j F):Set.InjOn (sumPairPoint b) F:=by
  intro p hp z hz he
  by_contra hne
  obtain ⟨i,hi,hSep⟩:=h p hp z hz hne
  have h1:=sumPairPoint_parent_dist b L i p
  have h2:=sumPairPoint_parent_dist b L i z
  have H:‖sumPairPoint b (sumPairParent L i p)-sumPairPoint b (sumPairParent L i z)‖≤
      ‖sumPairPoint b p-sumPairPoint b (sumPairParent L i p)‖+
      ‖sumPairPoint b z-sumPairPoint b (sumPairParent L i z)‖:=by
    have HH:=dist_triangle (sumPairPoint b (sumPairParent L i p)) (sumPairPoint b p) (sumPairPoint b (sumPairParent L i z))
    rw [dist_comm (sumPairPoint b (sumPairParent L i p)) (sumPairPoint b p),he] at HH
    rw [←he] at HH
    simpa [dist_eq_norm,he] using HH
  linarith

/-- Genuine multiscale separated-sum product, for arbitrary
actual finite child pair selections at every occupied parent.
Retained pairs are separated at some ancestral level; this
avoids any unsupported assertion of additive independence
between consecutive scales. -/
theorem separated_sum_tree {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P Q:Finset (Param d))
    (hP:P.Nonempty)(hQ:Q.Nonempty)(hPg:GridPoints (baseScale L n) P)(hQg:GridPoints (baseScale L n) Q)
    (c:ℕ→ℝ)(hc:∀i<n,0≤c i)
    (hLocal:∀i<n,∀p∈sumPairLevels L i P Q,
      ∃F⊆sumPairChildren L i P Q p,(c i:ℝ)≤F.card∧
        ∀x∈F,∀y∈F,x≠y→(4*(d:ℝ))*baseScale L (i+1)<‖sumPairPoint b x-sumPairPoint b y‖):
    (∏i∈Finset.range n,c i)≤((P+Q).card:ℝ):=by
  have hLevels:∀j≤n,∃F⊆sumPairLevels L j P Q,hierarchicalSep b L j F∧(∏i∈Finset.range j,c i)≤F.card:=by
    intro j hj
    induction j with
    |zero=>
      obtain ⟨p,hp⟩:=hP.image (snap (baseScale L 0))
      obtain ⟨q,hq⟩:=hQ.image (snap (baseScale L 0))
      refine ⟨{(p,q)},Finset.singleton_subset_iff.mpr (Finset.mem_product.mpr ⟨hp,hq⟩),?_,by simp⟩
      intro x hx y hy hne
      exact (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
    |succ j ih=>
      obtain ⟨F,hF,hSep,hCard⟩:=ih (by omega:j≤n)
      have hj':j<n:=by omega
      have hChoice:∀p:Param d×Param d,∃G:Finset (Param d×Param d),p∈F→
          G⊆sumPairChildren L j P Q p∧c j≤G.card∧
            ∀x∈G,∀y∈G,x≠y→(4*(d:ℝ))*baseScale L (j+1)<‖sumPairPoint b x-sumPairPoint b y‖:=by
        intro p
        by_cases hp:p∈F
        · obtain ⟨G,hG,hCg,hS⟩:=hLocal j hj' p (hF hp)
          exact ⟨G,fun _=>⟨hG,hCg,hS⟩⟩
        · exact ⟨∅,fun H=>(hp H).elim⟩
      choose G hG using hChoice
      let F':=F.biUnion G
      have hF':F'⊆sumPairLevels L (j+1) P Q:=by
        intro x hx
        obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp hx
        exact (sumPairChildren_mem ((hG p hp).1 hx)).1
      have hSep':hierarchicalSep b L (j+1) F':=by
        intro x hx y hy hne
        obtain ⟨p,hp,hxp⟩:=Finset.mem_biUnion.mp hx
        obtain ⟨q,hq,hyq⟩:=Finset.mem_biUnion.mp hy
        have hxPar:= (sumPairChildren_mem ((hG p hp).1 hxp)).2
        have hyPar:= (sumPairChildren_mem ((hG q hq).1 hyq)).2
        by_cases he:p=q
        · have hyq':y∈G p:=he.symm ▸ hyq
          have H:= (hG p hp).2.2 x hxp y hyq' hne
          refine ⟨j+1,le_rfl,?_⟩
          rw [sumPair_self (hF' hx),sumPair_self (hF' hy)]
          exact H
        · obtain ⟨i,hi,hS⟩:=hSep p hp q hq he
          refine ⟨i,hi.trans (Nat.le_succ j),?_⟩
          rw [←sumPairParent_nested hi x,←sumPairParent_nested hi y,hxPar,hyPar]
          exact hS
      have hD:∀p∈F,∀q∈F,p≠q→Disjoint (G p) (G q):=by
        intro p hp q hq hpq
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact hpq (((sumPairChildren_mem ((hG p hp).1 hz1)).2).symm.trans (sumPairChildren_mem ((hG q hq).1 hz2)).2)
      have hC:(F.card:ℝ)*c j≤F'.card:=by
        unfold F'
        rw [Finset.card_biUnion hD,Nat.cast_sum]
        calc
          _=∑p∈F,c j:=by simp
          _≤_:=Finset.sum_le_sum fun p hp=>(hG p hp).2.1
      refine ⟨F',hF',hSep',?_⟩
      rw [Finset.prod_range_succ]
      exact (mul_le_mul_of_nonneg_right hCard (hc j hj')).trans hC
  obtain ⟨F,hF,hSep,hCard⟩:=hLevels n le_rfl
  have hFSub:F⊆P×ˢQ:=by
    simpa [sumPairLevels,cubeParent_id hPg,cubeParent_id hQg] using hF
  have H:(F.image (sumPairPoint b)).card=F.card:=Finset.card_image_of_injOn (hierarchicalSep_sum_injective b L n F hSep)
  have hOut:F.image (sumPairPoint b)⊆P.image (framePoint b)+Q.image (framePoint b):=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp (hFSub hp)
    exact Finset.mem_add.mpr ⟨_,Finset.mem_image_of_mem _ h1,_,Finset.mem_image_of_mem _ h2,rfl⟩
  have hUp:=Finset.card_le_card hOut
  rw [H,framePoint_sumset_card] at hUp
  exact hCard.trans (by exact_mod_cast hUp)

end
end R339.CSWZ
