import R411.CapacityActual
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2600000

/-- Independently split each assigned simplex into true capacity-controlled
slab intersections. Nonempty child fibers, fixed d+3 nonzero facets,
disjoint interiors and the exact additive count M+|Q|/K are preserved. -/
theorem simplex_family_capacity {d M K:ℕ}(hd:0<d)(Kp:0<K)
    (z:Fin M→Fin (d+1)→DVec d)(ind:∀ i,AffineIndependent ℝ (z i))
    (disj:∀ i j,i≠j→Disjoint (interior (convexHull ℝ (range (z i)))) (interior (convexHull ℝ (range (z j)))))
    (R:ℝ)(hb:∀ i x,x∈convexHull ℝ (range (z i))→‖x‖≤R)
    {Q:Type}[Fintype Q](y:Q→DVec d)(inj:Function.Injective y)
    (cover:∀ q,∃ i,y q∈convexHull ℝ (range (z i))):
    ∃ (I:Type)(_ : Fintype I)(assign:Q→I)(parent:I→Fin M)
      (A:I→Fin (d+3)→DVec d)(b:I→Fin (d+3)→ℝ),
      (Fintype.card I:ℝ)≤(M:ℝ)+(Fintype.card Q:ℝ)/K ∧
      Function.Surjective assign ∧ (∀ i,Fintype.card {q:Q // assign q=i}≤K) ∧
      (∀ i j,A i j≠0) ∧
      (∀ i,geometryPolytope (A i) (b i)⊆convexHull ℝ (range (z (parent i)))) ∧
      (∀ i,(interior (geometryPolytope (A i) (b i))).Nonempty) ∧
      (∀ q,y q∈geometryPolytope (A (assign q)) (b (assign q))) ∧
      (∀ i j,i≠j→Disjoint (interior (geometryPolytope (A i) (b i))) (interior (geometryPolytope (A j) (b j)))) :=by
  choose pick picked using cover
  let U (i:Fin M):Type := {q:Q // pick q=i}
  letI (i:Fin M):Fintype (U i):=Fintype.ofFinite _
  have step (i:Fin M):
    ∃ m:ℕ,∃ (assign:U i→Fin m)(A:Fin m→Fin (d+3)→DVec d)(b:Fin m→Fin (d+3)→ℝ),
      (m:ℝ)≤1+(Fintype.card (U i):ℝ)/K ∧ Function.Surjective assign ∧
      (∀ j,Fintype.card {q:U i // assign q=j}≤K) ∧ (∀ j k,A j k≠0) ∧
      (∀ j,geometryPolytope (A j) (b j)⊆convexHull ℝ (range (z i))) ∧
      (∀ j,(interior (geometryPolytope (A j) (b j))).Nonempty) ∧
      (∀ q,y q.val∈geometryPolytope (A (assign q)) (b (assign q))) ∧
      (∀ j k,j≠k→Disjoint (interior (geometryPolytope (A j) (b j))) (interior (geometryPolytope (A k) (b k)))) :=by
    obtain ⟨P,e,p0,eq⟩:=simplex_halfspaces hd (z i) (ind i)
    have hi:(interior (geometryPolytope P e)).Nonempty:=by
      rw [eq,interior_convexHull_nonempty_iff_affineSpan_eq_top]
      exact (ind i).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [finrank_euclideanSpace_fin])
    obtain ⟨m,as,A,b,ct,sj,cap,nn,sub,int,mem,dj⟩:=polytope_capacity_split hd Kp P e p0 hi R
      (fun x hx=>hb i x (eq ▸ hx)) (fun q:U i=>y q.val)
      (fun q r he=>Subtype.ext (inj he)) (fun q=>by rw [eq];change y q.val∈convexHull ℝ (range (z i));have H:=picked q.val;rw [q.property] at H;exact H)
    exact ⟨m,as,A,b,ct,sj,cap,nn,fun j=>eq ▸ sub j,int,mem,dj⟩
  choose m as A b count surj cap nonz sub int mem dj using step
  let I:=Σ i:Fin M,Fin (m i)
  let assign (q:Q):I:=⟨pick q,as (pick q) ⟨q,rfl⟩⟩
  let normal (j:I):Fin (d+3)→DVec d:=A j.1 j.2
  let offset (j:I):Fin (d+3)→ℝ:=b j.1 j.2
  refine ⟨I,inferInstance,assign,Sigma.fst,normal,offset,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (Fintype.card (Σ i:Fin M,Fin (m i)):ℝ)≤_
    rw [Fintype.card_sigma,Nat.cast_sum]
    simp only [Fintype.card_fin]
    apply (Finset.sum_le_sum (fun i _=>count i)).trans_eq
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin,←Finset.sum_div,←Nat.cast_sum]
    have h:∑ i:Fin M,Fintype.card (U i)=Fintype.card Q:=by
      rw [←Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv pick)
    rw [h]
  · rintro ⟨i,j⟩
    obtain ⟨⟨q,hq⟩,h⟩:=surj i j
    refine ⟨q,?_⟩
    change pick q=i at hq
    subst i
    exact Sigma.ext rfl (heq_of_eq h)
  · rintro ⟨i,j⟩
    let E:{q:Q //assign q=⟨i,j⟩}→{q:U i //as i q=j}:=fun q=>by
      obtain ⟨q,hq⟩:=q
      have h:pick q=i:=congrArg Sigma.fst hq
      refine ⟨⟨q,h⟩,?_⟩
      change (⟨pick q,as (pick q) ⟨q,rfl⟩⟩ : I)=⟨i,j⟩ at hq
      revert j
      subst i
      intro j hq
      exact eq_of_heq (Sigma.mk.inj_iff.mp hq).2
    have Einj:Function.Injective E:=by
      intro q r eq
      exact Subtype.ext (congrArg (fun p=>p.val.val) eq)
    have H:=(Fintype.card_le_of_injective E Einj).trans (cap i j)
    convert H using 1
    congr 1
    exact Subsingleton.elim _ _
  · rintro ⟨i,j⟩ k;exact nonz i j k
  · rintro ⟨i,j⟩;exact sub i j
  · rintro ⟨i,j⟩;exact int i j
  · intro q;exact mem (pick q) ⟨q,rfl⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ ne
    by_cases h:i=i'
    · subst i'
      exact dj i j j' (fun eq=>ne (by subst j';rfl))
    · exact (disj i i' h).mono (interior_mono (sub i j)) (interior_mono (sub i' j'))

end
end R411.Capacity
