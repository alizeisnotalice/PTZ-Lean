import R411.ArrangementChains
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

lemma proper_of_rank_le {S:Finset (Face a c C)} (h:Chain a c C S)
    {r s:Face a c C}(hr:r∈S)(hs:s∈S)(ne:r≠s)(le:normalRank a s.val≤normalRank a r.val):
    Proper a c C r s := by
  rcases h r hr s hs ne with H|H
  · exact H
  · have L:=proper_rank a c C H;omega

lemma rank_le_below {S:Finset (Face a c C)} (h:Chain a c C S)
    {r s:Face a c C}(hr:r∈S)(hs:s∈S)(le:normalRank a s.val≤normalRank a r.val):
    below r.val s.val:=by
  by_cases eq:r=s
  · rw [eq];exact below_refl _
  · exact (proper_of_rank_le a c C h hr hs eq le).1

/-- The centers of nested actual sign strata are affinely independent.
The supporting equation which first becomes active in the next stratum
annihilates all lower centers but not the upper center. -/
theorem chain_independent {S:Finset (Face a c C)}(h:Chain a c C S):
    AffineIndependent ℝ (fun s:S=>center a c C s.val) :=by
  rw [affineIndependent_iff]
  intro T w hw hu
  by_contra! H
  obtain ⟨r,hr,hwr⟩:=H
  let U:=T.filter (fun i=>w i≠0)
  have Une:U.Nonempty:=⟨r,Finset.mem_filter.mpr ⟨hr,hwr⟩⟩
  let rank (i:S):ℕ:=normalRank a i.val.val
  obtain ⟨e,he,hmin⟩:=U.exists_min_image rank Une
  have heT: e∈T:=(Finset.mem_filter.mp he).1
  have he0:w e≠0:=(Finset.mem_filter.mp he).2
  have sumU : ∑ i∈U,w i=0:=by
    rw [←hw]
    exact Finset.sum_subset (Finset.filter_subset _ _) (by
      intro x xT xU
      by_contra h;exact xU (Finset.mem_filter.mpr ⟨xT,h⟩))
  have sumUV : ∑ i∈U,w i•center a c C i.val=0:=by
    rw [←hu]
    exact Finset.sum_subset (Finset.filter_subset _ _) (by
      intro x xT xU
      have h:w x=0:=by by_contra h;exact xU (Finset.mem_filter.mpr ⟨xT,h⟩)
      simp [h])
  let V:=U.erase e
  have vnon:V.Nonempty:=by
    by_contra! H
    have eq:V=∅:=Finset.not_nonempty_iff_eq_empty.mp H
    have P:=Finset.sum_erase_add _ w he
    change (∑ i∈V,w i)+w e=∑ i∈U,w i at P
    rw [eq,Finset.sum_empty,zero_add,sumU] at P
    exact he0 P
  obtain ⟨f,hf,hfmin⟩:=V.exists_min_image rank vnon
  have hfU: f∈U:=(Finset.mem_erase.mp hf).2
  have fe:f≠e:=(Finset.mem_erase.mp hf).1
  have prop:=proper_of_rank_le a c C h f.property e.property
    (show f.val≠e.val from fun eq=>fe (Subtype.ext eq)) (hmin f hfU)
  obtain ⟨j,hj,hne⟩:=strictBelow_exists prop
  have eN:value a c j (center a c C e.val)≠0:=
    fun z=>hne ((exactFace_zero a c (center_exact a c C e.val) j).1 z)
  have others (i:S)(hi:i∈V):value a c j (center a c C i.val)=0:=by
    have below:=rank_le_below a c C h i.property f.property (hfmin i hi)
    have zero:i.val.val j=none:=by rcases below j with h|h;exact h;exact h.trans hj
    exact (exactFace_zero a c (center_exact a c C i.val) j).2 zero
  have Sum: ∑ i∈U,w i*value a c j (center a c C i.val)=0:=by
    simp only [value,mul_add,Finset.sum_add_distrib,←Finset.sum_mul]
    rw [sumU,zero_mul,zero_add]
    have EE:=congrArg (fun v:DVec d=>inner ℝ (a j) v) sumUV
    beta_reduce at EE
    rw [inner_sum,inner_zero_right] at EE
    simpa only [real_inner_smul_right] using EE
  have p:=Finset.sum_erase_add _ (fun i=>w i*value a c j (center a c C i.val)) he
  change (∑ i∈V,w i*value a c j (center a c C i.val))+w e*value a c j (center a c C e.val)=_ at p
  have z:(∑ i∈V,w i*value a c j (center a c C i.val))=0:=
    Finset.sum_eq_zero fun i hi=>by rw [others i hi,mul_zero]
  rw [z,zero_add,Sum] at p
  exact (mul_ne_zero he0 eN) p

end
end R411.Arrangement
