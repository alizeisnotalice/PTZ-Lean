import R407.ActualFreeMinus
namespace R407
open MeasureTheory Set Matrix
open scoped ENNReal Pointwise
noncomputable section

abbrev SignedWord := FreeRankTwo × Bool
def signedAct (p:SignedWord) (x:RealMat 2) : RealMat 2 :=
  if p.2 then matrixAction realRankTwoEmbedding p.1 x else -matrixAction realRankTwoEmbedding p.1 x

def signedCenter (p:SignedWord) : RealMat 2 := signedAct p (fun i j => (1:Matrix (Fin 2) (Fin 2) ℝ) i j)

def signedInt (p:SignedWord) (i j:Fin 2) : ℤ :=
  if p.2 then (rankTwoEmbedding p.1).val i j else -(rankTwoEmbedding p.1).val i j

lemma signedCenter_int (p:SignedWord) (i j:Fin 2) : signedCenter p i j = (signedInt p i j:ℝ) := by
  rcases p with ⟨g,b⟩
  cases b <;> simp [signedCenter,signedAct,signedInt,matrixAction,alphaAct,realRankTwoEmbedding]

lemma signedCenter_injective : Function.Injective signedCenter := by
  intro p q h
  rcases p with ⟨g,b⟩
  rcases q with ⟨h',c⟩
  have he (i j:Fin 2) : signedInt (g,b) i j=signedInt (h',c) i j := by
    exact_mod_cast (show ((signedInt (g,b) i j):ℝ)=((signedInt (h',c) i j):ℝ) by rw [←signedCenter_int,←signedCenter_int,h])
  cases b <;> cases c
  · have hgh : rankTwoEmbedding g=rankTwoEmbedding h' := by
      apply Subtype.ext; ext i j
      simpa [signedInt] using he i j
    exact Prod.ext (rankTwoEmbedding_injective hgh) rfl
  · have hm := he 0 0
    change -(rankTwoEmbedding g).val 0 0 = (rankTwoEmbedding h').val 0 0 at hm
    have hg := (modFourRep_diagOdd g).1
    have hh := (modFourRep_diagOdd h').1
    change ((rankTwoEmbedding g).val 0 0:ZMod 4)=1 at hg
    change ((rankTwoEmbedding h').val 0 0:ZMod 4)=1 at hh
    have hz := congrArg (fun x:ℤ=>(x:ZMod 4)) hm
    simp only [Int.cast_neg,hg,hh] at hz
    exact ((by decide : (-1:ZMod 4) ≠ 1) hz).elim
  · have hm := he 0 0
    change (rankTwoEmbedding g).val 0 0 = -(rankTwoEmbedding h').val 0 0 at hm
    have hg := (modFourRep_diagOdd g).1
    have hh := (modFourRep_diagOdd h').1
    change ((rankTwoEmbedding g).val 0 0:ZMod 4)=1 at hg
    change ((rankTwoEmbedding h').val 0 0:ZMod 4)=1 at hh
    have hz := congrArg (fun x:ℤ=>(x:ZMod 4)) hm
    simp only [Int.cast_neg,hg,hh] at hz
    exact ((by decide : (-1:ZMod 4) ≠ 1) hz.symm).elim
  · have hgh : rankTwoEmbedding g=rankTwoEmbedding h' := by
      apply Subtype.ext; ext i j
      simpa [signedInt] using he i j
    exact Prod.ext (rankTwoEmbedding_injective hgh) rfl

lemma signedCenter_separated {p q:SignedWord} (hne:p ≠ q) :
    1 ≤ dist (signedCenter p) (signedCenter q) := by
  by_contra! h
  have he := (dist_pi_lt_iff (by norm_num:0 < (1:ℝ))).mp h
  apply hne
  apply signedCenter_injective
  funext i j
  have hh := (dist_pi_lt_iff (by norm_num:0 < (1:ℝ))).mp (he i) j
  rw [signedCenter_int,signedCenter_int,Real.dist_eq] at hh
  by_contra! hne'
  have hi : signedInt p i j ≠ signedInt q i j := by
    intro hz
    apply hne'
    simpa [signedCenter_int,hz]
  have habs := Int.one_le_abs (sub_ne_zero.mpr hi)
  have habs' : (1:ℝ) ≤ |((signedInt p i j:ℤ):ℝ)-((signedInt q i j:ℤ):ℝ)| := by exact_mod_cast habs
  linarith

lemma signedAct_cont (p:SignedWord) : Continuous (signedAct p) := by
  unfold signedAct
  split_ifs
  · exact matrixAction_cont _ _
  · exact (matrixAction_cont _ _).neg

lemma signedAct_neg (p:SignedWord) (x:RealMat 2) :
    signedAct (p.1,!p.2) x = -signedAct p x := by
  rcases p with ⟨g,b⟩
  cases b <;> simp [signedAct]

lemma matrixAction_neg (g:FreeRankTwo) (x:RealMat 2) :
    matrixAction realRankTwoEmbedding g (-x) = -matrixAction realRankTwoEmbedding g x := by
  change rmatMul (realRankTwoEmbedding g).val (-x) = -(rmatMul (realRankTwoEmbedding g).val x)
  simp [rmatMul,Matrix.mul_neg]

lemma signedAct_comp (s:FreeRankTwo) (p:SignedWord) (x:RealMat 2) :
    matrixAction realRankTwoEmbedding s (signedAct p x) = signedAct (s*p.1,p.2) x := by
  rcases p with ⟨g,b⟩
  cases b <;> simp [signedAct,matrixAction_neg,matrixAction_mul]

lemma signedAct_homeo (p:SignedWord) : ∃e:RealMat 2 ≃ₜ RealMat 2,
    (e:RealMat 2 → RealMat 2)=signedAct p := by
  refine ⟨{ toFun:=signedAct p
            invFun:=signedAct (p.1⁻¹,p.2)
            left_inv:=?_
            right_inv:=?_
            continuous_toFun:=signedAct_cont p
            continuous_invFun:=signedAct_cont _},rfl⟩
  · intro x
    rcases p with ⟨g,b⟩
    cases b <;> simp [signedAct,matrixAction_neg,←matrixAction_mul,matrixAction_one]
  · intro x
    rcases p with ⟨g,b⟩
    cases b <;> simp [signedAct,matrixAction_neg,←matrixAction_mul,matrixAction_one]

lemma signedAct_image_open (p:SignedWord) (E:Set (RealMat 2)) (hE:IsOpen E) :
    IsOpen (signedAct p '' E) := by
  obtain ⟨e,he⟩ := signedAct_homeo p
  rw [←he]
  exact e.isOpenMap _ hE

lemma signedAct_preserving (p:SignedWord) : MeasurePreserving (signedAct p) volume volume := by
  letI : (volume : Measure (RealMat 2)).IsAddHaarMeasure := by
    change (volume : Measure (Fin 2 → Fin 2 → ℝ)).IsAddHaarMeasure
    rw [volume_pi]
    letI : (volume : Measure (Fin 2 → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    infer_instance
  unfold signedAct
  split_ifs
  · exact matrixAction_measurePreserving _ _
  · exact (Measure.measurePreserving_neg volume).comp (matrixAction_measurePreserving _ _)

lemma signedAct_image_volume (p:SignedWord) (E:Set (RealMat 2)) (hE:IsOpen E) :
    (volume : Measure (RealMat 2)) (signedAct p '' E)=volume E := by
  have h := signedAct_preserving p
  have hm := (signedAct_image_open p E hE).measurableSet
  obtain ⟨e,he⟩ := signedAct_homeo p
  have hinj : Function.Injective (signedAct p) := by rw [←he]; exact e.injective
  have h' := h.measure_preimage hm.nullMeasurableSet
  rw [hinj.preimage_image] at h'
  exact h'.symm

/-- A genuinely open, positive finite seed with disjoint signed translates
on any finite index set. The seed need not contain the origin. -/
theorem signed_seed (L:Finset SignedWord) :
    ∃ E:Set (RealMat 2), IsOpen E ∧ 0 < (volume : Measure (RealMat 2)) E ∧ volume E < ∞ ∧
      (∀ p ∈ L,signedAct p '' E ⊆ Metric.ball (signedCenter p) (1/3)) ∧
      (↑L:Set SignedWord).PairwiseDisjoint (fun p=>signedAct p '' E) := by
  let x0 : RealMat 2 := fun i j=>(1:Matrix (Fin 2) (Fin 2) ℝ) i j
  let E := Metric.ball x0 1 ∩ ⋂ p ∈ L,signedAct p ⁻¹' Metric.ball (signedCenter p) (1/3)
  have hE : IsOpen E := Metric.isOpen_ball.inter (isOpen_biInter_finset (fun p _=> Metric.isOpen_ball.preimage (signedAct_cont p)))
  have hx : x0 ∈ E := by
    simp [E,x0,signedCenter]
  have hpos := hE.measure_pos volume ⟨x0,hx⟩
  have hfinite : (volume : Measure (RealMat 2)) E < ∞ :=
    (measure_mono (show E ⊆ Metric.ball x0 1 from inter_subset_left)).trans_lt (measure_ball_lt_top)
  have hsub : ∀p ∈ L,signedAct p '' E ⊆ Metric.ball (signedCenter p) (1/3) := by
    rintro p hp y ⟨z,hz,rfl⟩
    exact mem_iInter.mp (mem_iInter.mp hz.2 p) hp
  refine ⟨E,hE,hpos,hfinite,hsub,?_⟩
  intro p hp q hq hpq
  apply Disjoint.mono (hsub p hp) (hsub q hq)
  apply Metric.ball_disjoint_ball
  linarith [signedCenter_separated hpq]

end
end R407
