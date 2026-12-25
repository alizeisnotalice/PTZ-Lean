import R407.ActualOverlapPieces

namespace R407
open MeasureTheory Set Matrix
open scoped Pointwise ENNReal
noncomputable section

def signedUnion (U:Finset FreeRankTwo) (E:Set (RealMat 2)) : Set (RealMat 2) :=
  ⋃ p ∈ (U ×ˢ (Finset.univ:Finset Bool)),signedAct p '' E

lemma mem_signedUnion (U:Finset FreeRankTwo) (E:Set (RealMat 2)) (y:RealMat 2) :
    y ∈ signedUnion U E ↔ ∃g ∈ U,∃b:Bool,∃x ∈ E,signedAct (g,b) x=y := by
  simp only [signedUnion,mem_iUnion,mem_image,Finset.mem_product,Finset.mem_univ,and_true]
  constructor
  · rintro ⟨⟨g,b⟩,hg,x,hx,rfl⟩
    exact ⟨g,hg,b,x,hx,rfl⟩
  · rintro ⟨g,hg,b,x,hx,rfl⟩
    exact ⟨(g,b),hg,x,hx,rfl⟩

lemma signedUnion_open (U:Finset FreeRankTwo) (E:Set (RealMat 2)) (hE:IsOpen E) :
    IsOpen (signedUnion U E) :=
  isOpen_iUnion (fun p=>isOpen_iUnion (fun _=>signedAct_image_open p E hE))

lemma signedUnion_symmetric (U:Finset FreeRankTwo) (E:Set (RealMat 2)) :
    ∀ y:RealMat 2,y ∈ signedUnion U E → -y ∈ signedUnion U E := by
  intro y hy
  obtain ⟨g,hg,b,x,hx,rfl⟩ := (mem_signedUnion U E y).mp hy
  exact (mem_signedUnion U E _).mpr ⟨g,hg,!b,x,hx,signedAct_neg (g,b) x⟩

lemma signedUnion_volume (U:Finset FreeRankTwo) (E:Set (RealMat 2)) (hE:IsOpen E)
    (hd:(↑(U×ˢ(Finset.univ:Finset Bool)):Set SignedWord).PairwiseDisjoint (fun p=>signedAct p '' E)) :
    (volume : Measure (RealMat 2)) (signedUnion U E) = 2*U.card*volume E := by
  unfold signedUnion
  rw [measure_biUnion_finset hd (fun p _=>(signedAct_image_open p E hE).measurableSet)]
  simp_rw [signedAct_image_volume _ E hE]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product]
  simp [mul_comm,mul_left_comm,mul_assoc]

lemma image_signedUnion (s:FreeRankTwo) (U:Finset FreeRankTwo) (E:Set (RealMat 2)) :
    matrixAction realRankTwoEmbedding s '' signedUnion U E =
      signedUnion (U.image (fun g=>s*g)) E := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨g,hg,b,x,hx,rfl⟩ := (mem_signedUnion U E z).mp hz
    exact (mem_signedUnion _ _ _).mpr ⟨s*g,Finset.mem_image.mpr ⟨g,hg,rfl⟩,b,x,hx,(signedAct_comp s (g,b) x).symm⟩
  · intro hy
    obtain ⟨g,hg,b,x,hx,rfl⟩ := (mem_signedUnion _ _ _).mp hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨signedAct (u,b) x,(mem_signedUnion _ _ _).mpr ⟨u,hu,b,x,hx,rfl⟩,signedAct_comp s (u,b) x⟩

lemma finIntersect_subset_mul (F U:Finset FreeRankTwo) (hF:F.Nonempty) :
    finIntersect F U ⊆ F*U := by
  intro g hg
  have hf := hF
  obtain ⟨s,hs⟩:=hf
  exact Finset.mem_mul.mpr ⟨s,hs,s⁻¹*g,(mem_finIntersect hF).mp hg s hs,by group⟩

lemma signedUnion_intersection (F U:Finset FreeRankTwo) (hF:F.Nonempty) (E:Set (RealMat 2))
    (hd:(↑((F*U)×ˢ(Finset.univ:Finset Bool)):Set SignedWord).PairwiseDisjoint (fun p=>signedAct p '' E)) :
    geometricInter realRankTwoEmbedding F (signedUnion U E) = signedUnion (finIntersect F U) E := by
  ext y
  simp only [geometricInter,mem_iInter,image_signedUnion]
  constructor
  · intro hy
    have hf := hF
    obtain ⟨s0,hs0⟩:=hf
    obtain ⟨g,hg,b,x,hx,hyx⟩ := (mem_signedUnion _ _ _).mp (hy s0 hs0)
    have hg' : g ∈ F*U := by
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hg
      exact Finset.mem_mul.mpr ⟨s0,hs0,u,hu,rfl⟩
    refine (mem_signedUnion _ _ _).mpr ⟨g,(mem_finIntersect hF).mpr ?_,b,x,hx,hyx⟩
    intro s hs
    obtain ⟨w,hw,c,z,hz,hzy⟩ := (mem_signedUnion _ _ _).mp (hy s hs)
    have hw' : w ∈ F*U := by
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hw
      exact Finset.mem_mul.mpr ⟨s,hs,u,hu,rfl⟩
    have he : (g,b)=(w,c) := by
      by_cases he : (g,b)=(w,c)
      · exact he
      · exfalso
        have hp1 : (g,b) ∈ (↑((F*U)×ˢ(Finset.univ:Finset Bool)):Set SignedWord) := by
          simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_univ,and_true]
          exact hg'
        have hp2 : (w,c) ∈ (↑((F*U)×ˢ(Finset.univ:Finset Bool)):Set SignedWord) := by
          simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_univ,and_true]
          exact hw'
        have hd' := hd hp1 hp2 he
        exact Set.disjoint_left.mp hd' (show y ∈ signedAct (g,b) '' E from ⟨x,hx,hyx⟩)
          (show y ∈ signedAct (w,c) '' E from ⟨z,hz,hzy⟩)
    have hgw : g=w := congrArg Prod.fst he
    obtain ⟨u,hu,hh⟩:=Finset.mem_image.mp hw
    rw [hgw,←hh,←mul_assoc,inv_mul_cancel,one_mul]
    exact hu
  · intro hy s hs
    obtain ⟨g,hg,b,x,hx,hyx⟩ := (mem_signedUnion _ _ _).mp hy
    exact (mem_signedUnion _ _ _).mpr ⟨g,Finset.mem_image.mpr ⟨s⁻¹*g,(mem_finIntersect hF).mp hg s hs,by group⟩,b,x,hx,hyx⟩

/-- Exact open symmetric finite-volume orbit-piece realization of the
finite overlap ratio; no formal scalar volumes. -/
theorem signedUnion_exact_overlap (F U:Finset FreeRankTwo) (hF:F.Nonempty) (hU:U.Nonempty) :
    ∃ E W:Set (RealMat 2),IsOpen E ∧ 0 < (volume : Measure (RealMat 2)) E ∧ volume E < ∞ ∧
      IsOpen W ∧ (∀ y ∈ W,-y ∈ W) ∧ Bornology.IsBounded W ∧
      (volume : Measure (RealMat 2)) W=2*U.card*volume E ∧
      volume (geometricInter realRankTwoEmbedding F W)=2*(finIntersect F U).card*volume E := by
  let L := (U ∪ (F*U))×ˢ(Finset.univ:Finset Bool)
  obtain ⟨E,hE,hEp,hEf,hballs,hdis⟩:=signed_seed L
  have hsub : (↑(U×ˢ(Finset.univ:Finset Bool)):Set SignedWord) ⊆ ↑L := by
    rintro ⟨g,b⟩ hg
    simp [L] at *
    exact Or.inl hg
  have hsub' : (↑((F*U)×ˢ(Finset.univ:Finset Bool)):Set SignedWord) ⊆ ↑L := by
    rintro ⟨g,b⟩ hg
    simp [L] at *
    exact Or.inr hg
  have hsub'' : (↑((finIntersect F U)×ˢ(Finset.univ:Finset Bool)):Set SignedWord) ⊆ ↑L := by
    rintro ⟨g,b⟩ hg
    simp at hg
    exact hsub' (by simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_univ,and_true]; exact finIntersect_subset_mul F U hF hg)
  let W := signedUnion U E
  have hbound : Bornology.IsBounded W := by
    have hb : W ⊆ ⋃ p ∈ L,Metric.ball (signedCenter p) (1/3) := by
      intro y hy
      obtain ⟨g,hg,b,x,hx,rfl⟩ := (mem_signedUnion _ _ _).mp hy
      exact mem_iUnion.mpr ⟨(g,b),mem_iUnion.mpr ⟨hsub (by simp [hg]),hballs _ (hsub (by simp [hg])) ⟨x,hx,rfl⟩⟩⟩
    apply Bornology.IsBounded.subset _ hb
    exact (Bornology.isBounded_biUnion_finset L).mpr (fun p _=>Metric.isBounded_ball)
  refine ⟨E,W,hE,hEp,hEf,signedUnion_open U E hE,signedUnion_symmetric U E,hbound,
    signedUnion_volume U E hE (fun p hp q hq hpq=>hdis (hsub hp) (hsub hq) hpq),?_⟩
  rw [signedUnion_intersection F U hF E (fun p hp q hq hpq=>hdis (hsub' hp) (hsub' hq) hpq)]
  exact signedUnion_volume _ E hE (fun p hp q hq hpq=>hdis (hsub'' hp) (hsub'' hq) hpq)

end
end R407
