import R411.CapacityCuts
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2400000

lemma interior_upper_strict {d:ℕ}{v:DVec d}(v0:v≠0){L:ℝ}{C:Set (DVec d)}
    (h:∀ x∈C,inner ℝ v x≤ L){x:DVec d}(hx:x∈interior C):
    inner ℝ v x< L:=by
  have xl:=h x (interior_subset hx)
  by_contra! bad
  have eq:inner ℝ v x=L:=le_antisymm xl bad
  obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let t:ℝ:=ε/(2*‖v‖)
  have normp:0<‖v‖:=norm_pos_iff.mpr v0
  have tp:0<t:=div_pos ep (by positivity)
  have prod:t*‖v‖=ε/2:=by dsimp [t];field_simp;ring
  have bm:x+t•v∈Metric.ball x ε:=by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos tp,prod]
    linarith
  have H:=h _ (sub bm)
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,eq] at H
  linarith [mul_pos tp (sq_pos_of_pos normp)]

lemma slab_interiors_disjoint {d W:ℕ}{P:Fin W→DVec d}{e:Fin W→ℝ}{v:DVec d}(v0:v≠0)
    {l u l' u':ℝ}(gap:u≤l'):
    Disjoint (interior (geometryPolytope (slabNormals P v) (slabOffsets e l u)))
      (interior (geometryPolytope (slabNormals P v) (slabOffsets e l' u'))):=by
  rw [slabPolytope_eq,slabPolytope_eq]
  apply Set.disjoint_left.mpr
  intro x hx hy
  have H:=interior_upper_strict v0 (fun x hx=>hx.2.2 : ∀ x∈geometryPolytope P e∩{x|l≤ inner ℝ v x ∧ inner ℝ v x≤u},inner ℝ v x≤u) hx
  have Y: l'≤ inner ℝ v x:=(interior_subset hy).2.1
  linarith

/-- Actual capacity split for one polyhedral parent. The assigned
label-based capacity bound, surjectivity, true affine half-space geometry,
boundedness and disjoint interiors are all included. For empty assigned
label sets the family is empty; for every generated child the assigned
labels lie strictly inside its two parallel slab cuts. -/
theorem polytope_capacity_split {d W K:ℕ}(hd:0<d)(Kp:0<K)
    (P:Fin W→DVec d)(e:Fin W→ℝ)(p0:∀ i,P i≠0)
    (hi:(interior (geometryPolytope P e)).Nonempty)
    (R:ℝ)(hb:∀ x∈geometryPolytope P e,‖x‖≤R)
    {Q:Type}[Fintype Q](y:Q→DVec d)(inj:Function.Injective y)(mem:∀ i,y i∈geometryPolytope P e):
    ∃ M:ℕ,∃ (assign:Q→Fin M)(A:Fin M→Fin (W+2)→DVec d)(b:Fin M→Fin (W+2)→ℝ),
      (M:ℝ)≤1+(Fintype.card Q:ℝ)/K ∧ Function.Surjective assign ∧
      (∀ i,Fintype.card {q:Q // assign q=i}≤K) ∧
      (∀ i j,A i j≠0) ∧
      (∀ i,geometryPolytope (A i) (b i)⊆geometryPolytope P e) ∧
      (∀ i,(interior (geometryPolytope (A i) (b i))).Nonempty) ∧
      (∀ q,y q∈geometryPolytope (A (assign q)) (b (assign q))) ∧
      (∀ i j,i≠j→Disjoint (interior (geometryPolytope (A i) (b i))) (interior (geometryPolytope (A j) (b j)))) :=by
  let C:=geometryPolytope P e
  obtain ⟨v,v0,vinj⟩:=separating_direction hd y inj
  let n:=Fintype.card Q
  obtain ⟨E,mono⟩:=sorted_ranks (fun q=>inner ℝ v (y q)) vinj
  let f:Fin n→ℝ:=fun i=>inner ℝ v (y (E i))
  let L:ℝ:=‖v‖*R+1
  have R0:0≤R:=by
    obtain ⟨x,hx⟩:=hi
    exact (norm_nonneg _).trans (hb x (interior_subset hx))
  have Lp:0≤ L:=by dsimp[L];positivity
  have bound (i:Fin n):-L<f i ∧ f i< L:=by
    have X:=abs_real_inner_le_norm v (y (E i))
    have Y:=mul_le_mul_of_nonneg_left (hb _ (mem (E i))) (norm_nonneg v)
    change |f i|≤_ at X
    have HH:=abs_le.mp (X.trans Y)
    dsimp[L];constructor <;> linarith only [HH.1,HH.2]
  let M:=groupCount n K
  let assign (q:Q):Fin M:=groupIndex Kp (E.symm q)
  let l (i:Fin M):ℝ:=cutValue f L (K*i.val)
  let u (i:Fin M):ℝ:=cutValue f L (K*(i.val+1))
  let A (_i:Fin M):Fin (W+2)→DVec d:=slabNormals P v
  let b (i:Fin M):Fin (W+2)→ℝ:=slabOffsets e (l i) (u i)
  have surj:Function.Surjective assign:=(groupIndex_surjective Kp).comp E.symm.surjective
  have groupMem (q:Q): l (assign q)< inner ℝ v (y q) ∧ inner ℝ v (y q)<u (assign q):=by
    have H:=group_cut_bracket Kp mono bound (E.symm q)
    simpa [l,u,assign,f] using H
  refine ⟨M,assign,A,b,groupCount_real_le n K Kp,surj,?_,fun i=>slabNormals_ne_zero P p0 v0,?_,?_,?_,?_⟩
  · intro i
    let F:{q:Q //assign q=i} ↪ {k:Fin n//groupIndex Kp k=i}:=
      ⟨fun q=>⟨E.symm q.val,q.property⟩,fun q r eq=>Subtype.ext (E.symm.injective (congrArg Subtype.val eq))⟩
    exact (Fintype.card_le_of_injective F F.injective).trans (groupIndex_card Kp i)
  · intro i
    change geometryPolytope (slabNormals P v) (slabOffsets e (l i) (u i))⊆C
    rw [slabPolytope_eq]
    exact inter_subset_left
  · intro i
    obtain ⟨q,rfl⟩:=surj i
    exact slab_interior_nonempty P e v _ _ hi (y q) (mem q) (groupMem q).1 (groupMem q).2
  · intro q
    change y q∈geometryPolytope (slabNormals P v) (slabOffsets e (l (assign q)) (u (assign q)))
    rw [slabPolytope_eq]
    exact ⟨mem q,(groupMem q).1.le,(groupMem q).2.le⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact slab_interiors_disjoint v0 (group_cut_separated Lp mono bound lt)
    · exact (slab_interiors_disjoint v0 (group_cut_separated Lp mono bound lt)).symm

end
end R411.Capacity
