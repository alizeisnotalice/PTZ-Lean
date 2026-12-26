import AcuteSets.ProjectedLength

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

/-- Actual endpoint partition induced by a literal directed matching. -/
theorem directed_matching_partition {E : Finset (Point (n+1)×Point (n+1))}
    (hE : IsDirectedMatching S E) :
    let P := E.image Prod.fst
    let Q := E.image Prod.snd
    let U := S\(P∪Q)
    P⊆S ∧ Q⊆S ∧ U⊆S ∧ Disjoint P Q ∧ Disjoint P U ∧ Disjoint Q U ∧
    P.card=E.card ∧ Q.card=E.card ∧ P.card+Q.card+U.card=S.card ∧
    Set.InjOn Prod.fst (E:Set (Point (n+1)×Point (n+1))) ∧
    Set.InjOn Prod.snd (E:Set (Point (n+1)×Point (n+1))) := by
  classical
  let P := E.image Prod.fst
  let Q := E.image Prod.snd
  let U := S\(P∪Q)
  have hPinj : Set.InjOn Prod.fst (E:Set (Point (n+1)×Point (n+1))) := by
    intro e he g hg heq
    by_contra! heg
    have hd := hE.2 he hg heg
    exact Finset.disjoint_left.mp hd (show e.1∈({e.1,e.2}:Finset _) by simp) (show e.1∈({g.1,g.2}:Finset _) by simp [heq])
  have hQinj : Set.InjOn Prod.snd (E:Set (Point (n+1)×Point (n+1))) := by
    intro e he g hg heq
    by_contra! heg
    have hd := hE.2 he hg heg
    exact Finset.disjoint_left.mp hd (show e.2∈({e.1,e.2}:Finset _) by simp) (show e.2∈({g.1,g.2}:Finset _) by simp [heq])
  have hP : P⊆S := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact (hE.1 e he).1
  have hQ : Q⊆S := by
    intro q hq
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hq
    exact (hE.1 e he).2.1
  have hU : U⊆S := Finset.sdiff_subset
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨e,he,hep⟩ := Finset.mem_image.mp hp
    obtain ⟨g,hg,hgp⟩ := Finset.mem_image.mp hq
    by_cases heg : e=g
    · subst g
      exact (hE.1 e he).2.2 (hep.trans hgp.symm)
    · have hd := hE.2 (show e∈(E:Set _) from he) (show g∈(E:Set _) from hg) heg
      exact Finset.disjoint_left.mp hd (show p∈({e.1,e.2}:Finset _) by simp [hep]) (show p∈({g.1,g.2}:Finset _) by simp [hgp])
  have hPU : Disjoint P U := by
    rw [Finset.disjoint_left]
    intro p hp hu
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union.mpr (Or.inl hp))
  have hQU : Disjoint Q U := by
    rw [Finset.disjoint_left]
    intro p hp hu
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union.mpr (Or.inr hp))
  have hPcard : P.card=E.card := Finset.card_image_of_injOn hPinj
  have hQcard : Q.card=E.card := Finset.card_image_of_injOn hQinj
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hP hQ)
  change U.card+(P∪Q).card=S.card at hcard
  rw [Finset.card_union_of_disjoint hPQ] at hcard
  refine ⟨hP,hQ,hU,hPQ,hPU,hQU,hPcard,hQcard,?_,hPinj,hQinj⟩
  change P.card+Q.card+U.card=S.card
  omega

/-- Exact manuscript Lemma 2.2, for any finite directed matching in the
actual transformed acute set, any unit vector, and the actual covariance
normalization of the true difference body. -/
theorem projected_length (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S : Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1), directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (E : Finset (Point (n+1)×Point (n+1))) (hE : IsDirectedMatching S E)
    {a : Point (n+1)} (ha : ‖a‖=1) :
    let ρ := ((1/2:ℝ)^(n+1))*S.card
    let f := ((1/2:ℝ)^(n+1))*(2*E.card)
    ((1/2:ℝ)^(n+1))*(∑ e∈E,⟪a,W e.2-W e.1⟫_ℝ)≤(2-ρ+f)*Real.sqrt 3/2 := by
  classical
  let P := E.image Prod.fst
  let Q := E.image Prod.snd
  let U := S\(P∪Q)
  obtain ⟨hP,hQ,hU,hPQ,hPU,hQU,hPc,hQc,hcard,hPinj,hQinj⟩ := directed_matching_partition hE
  have hSpos : 0<S.card := by
    by_contra! h
    have he : S=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    obtain ⟨x,hx⟩ := hfull
    have hx' := interior_subset hx
    simp [hull,he] at hx'
  have h := partition_projected_length W hS hfull hW P Q U hP hQ hU hPU hQU (hPc.trans hQc.symm) hcard hSpos ha
  have hPsum : (∑ p∈P,⟪a,W p⟫_ℝ)=∑ e∈E,⟪a,W e.1⟫_ℝ := Finset.sum_image (fun _ he _ hg heq=>hPinj he hg heq)
  have hQsum : (∑ q∈Q,⟪a,W q⟫_ℝ)=∑ e∈E,⟪a,W e.2⟫_ℝ := Finset.sum_image (fun _ he _ hg heq=>hQinj he hg heq)
  rw [hPsum,hQsum,hPc,←Finset.sum_sub_distrib] at h
  simp_rw [inner_sub_right]
  exact h

/-- Actual arrow collection from Lemma 4.1 is one such directed matching;
therefore the projected-length estimate applies directly to those arrows. -/
theorem arrows_matching_isDirected (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point (n+1)))) {x : Point (n+1)} (hx : x∉secondBody W lam S) :
    IsDirectedMatching S (arrows W lam S x) := by
  refine ⟨?_,arrows_pairwise_endpoints W hlam hS hx⟩
  intro e he
  have ha := mem_arrows_iff.mp he
  exact ⟨ha.1,ha.2.1,arrow_noloop W hx ha⟩

/-- A single genuine covariance map gives the exact projected-length
inequality simultaneously for all directed matchings and directions. -/
theorem exists_covariance_projected_length (hS : IsAcute (S : Set (Point (n+1))))
    (hfull : (interior (hull S)).Nonempty) :
    ∃ W : Point (n+1) ≃L[ℝ] Point (n+1),
      (∀ v : Point (n+1), directionalMoment (W '' differenceBody S) v=‖v‖^2) ∧
      (∀ v : Point (n+1), ∫ x,⟪v,x⟫_ℝ ∂normalizedBody (W '' differenceBody S)=0) ∧
      ∀ E : Finset (Point (n+1)×Point (n+1)), IsDirectedMatching S E → ∀ a : Point (n+1), ‖a‖=1 →
      let ρ := ((1/2:ℝ)^(n+1))*S.card
      let f := ((1/2:ℝ)^(n+1))*(2*E.card)
      ((1/2:ℝ)^(n+1))*(∑ e∈E,⟪a,W e.2-W e.1⟫_ℝ)≤(2-ρ+f)*Real.sqrt 3/2 := by
  obtain ⟨W,hW⟩ := exists_whitening (D_compact (S:=S)) (D_positive_of_hull_interior hfull)
  exact ⟨W,hW,normalizedBody_mean_zero (imageD_symmetric W),fun E hE a ha=>projected_length W hS hfull hW E hE ha⟩

end AcuteSets
