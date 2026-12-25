import Gilbert.SourceBound
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
/-- Equal-mass free-star necessary conditions: realization of the geometric
subset tests and the equality in full balance, as used in V2 §4.1. -/
theorem equal_mass_reduction {d n : ℕ} {p : ℝ} (hp : 0<p) (hn : n ∈ equalMassCounts d p) :
    2 ≤ n ∧ ∃ (q : ℕ) (s : Finset (Fin q)) (e : Fin q → Space d) (u : Space d),
      s.card=n ∧ (∀ i ∈ s, ‖e i‖=1) ∧ ‖u‖=1 ∧ (∑ i ∈ s,e i) = (n:ℝ)^p • u ∧
      ∀ t ⊆ s, ‖∑ i ∈ t,e i‖ ≤ (t.card:ℝ)^p := by
  classical
  obtain ⟨G,z,v,opt,hstar,restr,hn⟩ := hn
  have degree := G.star_outgoing_degree hstar
  obtain ⟨_,⟨free,branch⟩,zv,⟨j,hjt,hjh⟩,all⟩ := hstar
  have n2 : 2≤n := by omega
  let s := Finset.univ.filter (fun i => G.tail i=v)
  have scard : s.card=n := by dsimp only [s]; omega
  have outs (i : Fin G.n) (hi : i ∈ s) : G.tail i=v := (Finset.mem_filter.mp hi).2
  have nj : j ∉ s := by intro h; exact zv (hjt.symm.trans (outs _ h))
  have parts : (Finset.univ : Finset (Fin G.n))=insert j s := by
    ext k; simp only [Finset.mem_univ,Finset.mem_insert,true_iff]
    rcases all k with h|h
    · exact Or.inl (G.simple k j (Or.inl ⟨h.1.trans hjt.symm,h.2.trans hjh.symm⟩))
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0<s.card by omega)
  let m := G.mass k
  have mpos : 0 < m := G.positive k
  have hm (i : Fin G.n) (hi : i ∈ s) : G.mass i=m := by
    have hR := restr.2 1 (by simp)
    have mi : G.mass i ∈ G.outgoingMasses v := Finset.mem_image_of_mem _ hi
    have mk : m ∈ G.outgoingMasses v := Finset.mem_image_of_mem _ hk
    exact le_antisymm (by simpa using hR _ mi _ mk) (by simpa using hR _ mk _ mi)
  have jin : G.signedIn v j=G.mass j := by
    have : G.tail j≠v := fun h => zv (hjt.symm.trans h)
    simp [Network.signedIn,hjh,this]
  have sout (i : Fin G.n) (hi : i ∈ s) : G.signedIn v i = -m := by
    have hh : G.head i≠v := fun h => G.loopless i ((outs i hi).trans h.symm)
    simp [Network.signedIn,hh,outs i hi,hm i hi]
  have jm : G.mass j = n*m := by
    have h := G.boundary_signed v
    rw [free,parts,Finset.sum_insert nj,jin,Finset.sum_congr rfl sout] at h
    simp only [Finset.sum_const,nsmul_eq_mul,scard] at h
    linarith
  let e := G.outward v
  let u := -e j
  have unit : ‖u‖=1 := by simp only [u,norm_neg,e,G.outward_unit v j (Or.inr hjh)]
  have bal := G.balance_vector hp opt free
  rw [parts,Finset.sum_insert nj,jm] at bal
  have weighted (t : Finset (Fin G.n)) (ht : t⊆s) :
      (∑ i ∈ t, G.mass i^p • G.outward v i) = m^p • ∑ i ∈ t,e i := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i hi; rw [hm i (ht hi)]
  rw [weighted s (by rfl), Real.mul_rpow (Nat.cast_nonneg _) mpos.le] at bal
  refine ⟨n2,G.n,s,e,u,scard,fun i hi => G.outward_unit v i (Or.inl (outs i hi)),unit,?_,?_⟩
  · have P := Real.rpow_pos_of_pos mpos p
    apply (smul_right_injective (Space d) P.ne')
    dsimp only [u]
    rw [smul_neg, smul_neg,smul_smul,mul_comm]
    exact eq_neg_of_add_eq_zero_right bal
  · intro t ht
    have h := G.split_unsigned p hp.le opt v t
    rw [weighted t ht,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos mpos p)] at h
    rw [Finset.sum_congr rfl (fun i hi => hm i (ht hi)),Finset.sum_const,nsmul_eq_mul,
      Real.mul_rpow (Nat.cast_nonneg _) mpos.le,mul_comm ((t.card:ℝ)^p)] at h
    exact (mul_le_mul_left (Real.rpow_pos_of_pos mpos p)).mp h
end GS
