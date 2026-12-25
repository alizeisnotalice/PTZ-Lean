import Gilbert.EqualFixedMatch
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
/-- Strict subadditivity used to rule out two parallel outgoing leaves,
including the case of unequal outgoing masses. -/
theorem strict_mass_sum {a b p:ℝ} (a0:0<a) (b0:0<b) (hp:p<1) :
    (a+b)^p<a^p+b^p := by
  have x:=Real.rpow_lt_rpow_of_neg a0 (show a<a+b by linarith) (show p-1<0 by linarith)
  have y:=Real.rpow_lt_rpow_of_neg b0 (show b<a+b by linarith) (show p-1<0 by linarith)
  have e (t:ℝ) (t0:0<t) : t^p=t^(p-1)*t := by
    conv_lhs => rw [show p=(p-1)+1 by ring]
    rw [Real.rpow_add_one t0.ne']
  rw [e _ (add_pos a0 b0),e _ a0,e _ b0]
  nlinarith only [mul_lt_mul_of_pos_right x a0,mul_lt_mul_of_pos_right y b0]

/-- Every realized one-source free-star count is realized by an optimal
source-centred network with exactly the same outgoing mass spectrum. -/
theorem star_to_source {d n:ℕ} {p:ℝ} (p0:0<p) (p1:p<1) {H:Option ℕ} {R:Option ℝ}
    (h:n∈starSinkCounts d p H R) : n∈sourceDegrees d p H R := by
  classical
  obtain ⟨G,z,v,opt,star,restr,deg⟩:=h
  let S:=Finset.univ.filter (fun i=>G.tail i=v)
  have ns:S.card=n := by have t:=G.star_outgoing_degree star;change G.degree v=S.card+1 at t;omega
  have n0:0<n := by have := star.2.1.2;omega
  let f:Fin n ≃ S := (S.equivFinOfCardEq ns).symm
  let emb:Fin n ↪ Fin G.n := f.toEmbedding.trans (Function.Embedding.subtype _)
  have mem (i:Fin n) : emb i∈S := (f i).2
  let e := fun i:Fin n => G.outward v (emb i)
  let m := fun i:Fin n => G.mass (emb i)
  have unit i : ‖e i‖=1 := G.outward_unit _ _ (Or.inl (Finset.mem_filter.mp (mem i)).2)
  have pos i : 0 < m i := G.positive (emb i)
  have test (I:Finset (Fin n)) : ‖∑ i∈I,m i^p • e i‖ ≤ (∑ i∈I,m i)^p := by
    simpa only [Finset.sum_map,m,e] using G.split_unsigned p p0.le opt v (I.map emb)
  have inj : Function.Injective e := by
    intro i j eq
    by_contra ij
    have B:=test {i,j}
    simp only [Finset.sum_insert (Finset.notMem_singleton.mpr ij),Finset.sum_singleton,eq,←add_smul,norm_smul,
       Real.norm_eq_abs,abs_of_pos (add_pos (Real.rpow_pos_of_pos (pos i) _) (Real.rpow_pos_of_pos (pos j) _)),unit,mul_one] at B
    exact (not_lt.mpr B) (strict_mass_sum (pos _) (pos _) p1)
  let F := sourceStar e m pos unit inj
  have Fopt := sourceStar_optimal e m pos unit inj n0 p0 p1 test
  have nonzero i : e i≠0 := by intro he; have :=unit i;rw [he,norm_zero] at this; norm_num at this
  have src : F.IsOnlySource 0 := by
    have mass : 0<∑ i,m i := Finset.sum_pos' (fun i _ => (pos i).le) ⟨⟨0,n0⟩,Finset.mem_univ _,pos _⟩
    constructor
    · rw [sourceStar_boundary,sinkBoundary_eval];simpa [nonzero] using mass
    · intro x hx
      rw [sourceStar_boundary,sinkBoundary_eval,if_neg hx.symm,sub_zero]
      exact Finset.sum_nonneg fun i _=>by split_ifs <;> first | exact (pos _).le | exact le_rfl
  have same : F.outgoingMasses 0 = G.outgoingMasses v := by
    ext b
    simp only [Network.outgoingMasses,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,_,rfl⟩; exact ⟨emb i,(Finset.mem_filter.mp (mem i)).2,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      let j' : S := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      refine ⟨f.symm j',rfl,?_⟩
      change G.mass (f (f.symm j')).val = G.mass j
      rw [f.apply_symm_apply]
  refine ⟨F,0,Fopt,src,?_,?_⟩
  · unfold Network.restricted at restr ⊢; rwa [same]
  · simp [F,sourceStar,Network.degree]
end GS
