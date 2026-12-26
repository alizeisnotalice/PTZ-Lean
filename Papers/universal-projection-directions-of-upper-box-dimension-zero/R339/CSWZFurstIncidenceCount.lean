import R339.CSWZFurstGridGeometry
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Exact double count with one genuine output cell per fine
incidence. Finite cardinality, not a probability surrogate. -/
theorem finite_fiber_double_count {I J:Type*}(A:Finset I)(B:Finset J)(E:I→Finset J)(K H:ℕ)
    (hE:∀i∈A,E i⊆B)(hH:∀i∈A,H≤(E i).card)(hK:∀j∈B,(A.filter fun i=>j∈E i).card≤K):
    A.card*H≤B.card*K:=by
  have hEq:∑i∈A,(E i).card=∑j∈B,(A.filter fun i=>j∈E i).card:=by
    calc
      _=∑i∈A,∑j∈B,if j∈E i then 1 else 0:=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [←Finset.sum_filter]
        have H:B.filter (fun j=>j∈E i)=E i:=by ext j;simp only [Finset.mem_filter];exact ⟨And.right,fun hj=>⟨hE i hi hj,hj⟩⟩
        rw [H]
        simp
      _=∑j∈B,∑i∈A,if j∈E i then 1 else 0:=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl
        intro j hj
        rw [←Finset.sum_filter]
        simp
  calc
    _=∑_i∈A,H:=by simp
    _ ≤ ∑i∈A,(E i).card:=Finset.sum_le_sum hH
    _=_:=hEq
    _ ≤ ∑_j∈B,K:=Finset.sum_le_sum hK
    _=_:=by simp

def affineNeighborhoodCount {k m:ℕ}(j n:ℕ)(R:ℤ)(F:Finset (AffineGridCode k m))(z:AffineGridCode k m):ℕ:=
  (F.filter fun c=>affineCodeParent j n c∈affineCoarseNeighbors R z).card

/-- Coarse cells with many fine cells pay for their total number,
because actual coarse neighborhoods have fixed bounded overlap. -/
theorem coarse_affine_total_count {k m j n:ℕ}(R:ℤ)(hR:0≤R)(G F:Finset (AffineGridCode k m))(N:ℕ)
    (hN:∀z∈G,N≤affineNeighborhoodCount j n R F z):
    G.card*N≤F.card*(2*R+1).toNat^k:=by
  refine finite_fiber_double_count G F (fun z=>F.filter fun c=>affineCodeParent j n c∈affineCoarseNeighbors R z) _ N
    (fun _ _=>Finset.filter_subset _ _) hN ?_
  intro c hc
  refine (Finset.card_le_card (t:=affineCoarseNeighbors R (affineCodeParent j n c)) ?_).trans_eq (affineCoarseNeighbors_card hR _)
  intro z hz
  simp only [Finset.mem_filter] at hz
  exact affineCoarseNeighbors_symm hz.2.2

/-- A set of fine cells inside a fixed coarse point cube is paid
for by all of that cube's coarse shading labels. -/
theorem coarse_affine_local_upper {k m j n:ℕ}(hn:n≤j)(q:Param (k+m))(P:Finset (Param (k+m)))
    (hBox:∀p∈P,p∈unitCube (k+m))(hq:∀p∈P,snap (dyScale n) p=q)
    (S:Param (k+m)→Finset (Lattice (k*m)))(T:Finset (Lattice (k*m)))
    (hDir:∀p∈P,∀g∈S p,∀a,|gridCenter (dyScale j) g a|≤1)
    (hT:∀p∈P,∀g∈S p,directionParent j n g∈T)
    (F:Finset (AffineGridCode k m))(hF:affineGridFamily j P S⊆F)(N:ℕ)
    (hN:∀g∈T,affineNeighborhoodCount j n (2*m+2:ℕ) F (affinePairCode n q g)≤N):
    (affineGridFamily j P S).card≤T.card*N:=by
  let Z:=T.biUnion fun g=>F.filter fun c=>affineCodeParent j n c∈affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n q g)
  have hSub:affineGridFamily j P S⊆Z:=by
    intro c hc
    obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    refine Finset.mem_biUnion.mpr ⟨directionParent j n g,hT p hp g hg,Finset.mem_filter.mpr ⟨hF hc,?_⟩⟩
    simpa only [hq p hp] using affine_parent_near hn p (hBox p hp) g (hDir p hp g hg)
  calc
    _ ≤ Z.card:=Finset.card_le_card hSub
    _ ≤ ∑g∈T,(F.filter fun c=>affineCodeParent j n c∈affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n q g)).card:=Finset.card_biUnion_le
    _ ≤ ∑_g∈T,N:=Finset.sum_le_sum hN
    _=_:=by simp

/-- Actual local zoomed-shading lower count. Each child direction
of every chosen zoomed incident affine cell is an actual original
fine incidence; bounded multiplicity is precisely the previous
geometric zoom recovery lemma. -/
theorem affine_zoom_local_lower {k m j n:ℕ}(hn:n≤j)(q:Param (k+m))(P:Finset (Param (k+m)))
    (hq:∀p∈P,snap (dyScale n) p=q)(S T:Param (k+m)→Finset (Lattice (k*m)))
    (H:ℕ)(hT:∀p∈P,∀g∈T p,H≤((S p).filter fun v=>directionParent j (j-n) v=g).card):
    let f:=fun p:Param (k+m)=>(dyScale n)⁻¹ • (p-q)
    let P':=P.image f
    let T':=fun p:Param (k+m)=>T (q+dyScale n • p)
    (affineGridFamily (j-n) P' T').card*H ≤ (affineGridFamily j P S).card*(2*m+5)^k:=by
  let f:=fun p:Param (k+m)=>(dyScale n)⁻¹ • (p-q)
  let P':=P.image f
  let T':=fun p:Param (k+m)=>T (q+dyScale n • p)
  let B:=affineGridFamily j P S
  let A:=affineGridFamily (j-n) P' T'
  let r:ℤ:=(m:ℤ)+2
  have hinv:∀p,q+dyScale n • f p=p:=by
    intro p
    unfold f
    rw [smul_smul,mul_inv_cancel₀ (dyScale_pos n).ne',one_smul]
    abel
  have hChoice:∀z:AffineGridCode k m,∃p:Param (k+m),z∈A→p∈P∧z.1∈T p∧affinePairCode (j-n) (f p) z.1=z:=by
    intro z
    by_cases hz:z∈A
    · obtain ⟨p',hp',g,hg,he⟩:=affineGridFamily_mem.mp hz
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hp'
      dsimp [T'] at hg
      rw [hinv p] at hg
      have hg':g=z.1:=congrArg Prod.fst he
      exact ⟨p,fun _=>⟨hp,hg' ▸ hg,hg' ▸ he⟩⟩
    · exact ⟨0,fun hc=>(hz hc).elim⟩
  choose p hp using hChoice
  let E:=fun z=>((S (p z)).filter fun g=>directionParent j (j-n) g=z.1).image (affinePairCode j (p z))
  have hE:∀z∈A,E z⊆B:=by
    intro z hz c hc
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hc
    exact affineGridFamily_mem.mpr ⟨p z,(hp z hz).1,g,(Finset.mem_filter.mp hg).1,rfl⟩
  have hH:∀z∈A,H≤(E z).card:=by
    intro z hz
    unfold E
    rw [Finset.card_image_of_injective _ (fun _ _ he=>congrArg Prod.fst he)]
    exact hT _ (hp z hz).1 _ (hp z hz).2.1
  refine finite_fiber_double_count A B E (((2:ℕ)*m+5)^k) H hE hH ?_
  intro c hc
  let C:=affineCoarseNeighbors r (directionParent j (j-n) c.1,gridIndex (dyScale (j-n)) (affineFineZoom j n q c))
  refine (Finset.card_le_card (t:=C) ?_).trans_eq (by unfold C;rw [affineCoarseNeighbors_card (by unfold r;positivity)];unfold r;congr 1)
  intro z hzz
  simp only [Finset.mem_filter] at hzz
  have hzA:z∈A:=hzz.1
  obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hzz.2
  have H1:=affine_zoom_near hn (p z) q (hq _ (hp z hzA).1) g
  have hg':directionParent j (j-n) g=z.1:=(Finset.mem_filter.mp hg).2
  dsimp at H1
  rw [hg',(hp z hzA).2.2] at H1
  simpa [C,affinePairCode,r,hg'] using H1

end
end R339.CSWZ
