import R407.ActualWordBall
import R407.GPPWFreeWords
namespace R407
open scoped BigOperators InnerProductSpace
open Finset FreeGroup
noncomputable section
abbrev GPPWOp := GroupHilbert FreeRankTwo →L[ℂ] GroupHilbert FreeRankTwo
def gppwRadialOp (n:ℕ) : GPPWOp := ∑ g ∈ wordShell n, leftRegular g
def gppwAdjacency : GPPWOp := ∑ a:Letter, leftRegular (letter a)

lemma gppwRadial_zero : gppwRadialOp 0 = 1 := by simp [gppwRadialOp,wordShell,leftRegular_one]
lemma gppwLetter_injective : Function.Injective letter := by
  intro a b hab
  have := congrArg FreeGroup.toWord hab
  simpa [toWord_letter] using this
lemma gppwRadial_one : gppwRadialOp 1 = gppwAdjacency := by
  have hh : wordShell 1 = (Finset.univ : Finset Letter).image letter := by
    ext w
    rw [mem_wordShell,Finset.mem_image]
    constructor
    · intro hw
      rcases (wordBall_one_mem w).mp ((mem_wordBall _ _).mpr hw.le) with rfl | ⟨a,rfl⟩
      · simp at hw
      · simp
    · rintro ⟨a,ha,rfl⟩
      exact norm_letter a
  rw [gppwRadialOp,hh,Finset.sum_image]
  · rfl
  · exact fun a ha b hb h => gppwLetter_injective h

lemma gppw_good_sum (u:FreeRankTwo) :
    (∑ a ∈ Finset.univ.filter (fun a:Letter => goodLetter a u), leftRegular (letter a*u)) =
      ∑ w ∈ children u,leftRegular w := by
  unfold children
  rw [Finset.sum_image]
  exact fun a ha b hb h => gppwLetter_injective (mul_right_cancel h)

lemma gppw_bad_filter {u w:FreeRankTwo} (hw:w∈children u) :
    ∃ a:Letter, (Finset.univ.filter (fun b:Letter => ¬goodLetter b w))={a} ∧ letter a*w=u := by
  obtain ⟨b,hb,rfl⟩ := mem_children.mp hw
  refine ⟨flipLetter b,?_,?_⟩
  · ext a
    simp [goodLetter,(goodLetter_iff _ _).mp hb]
    constructor
    · intro h
      rw [h,flipLetter_flip]
    · intro h
      rw [h,flipLetter_flip]
  · rw [← letter_inv,← mul_assoc,inv_mul_cancel,one_mul]

lemma gppw_bad_sum {u w:FreeRankTwo} (hw:w∈children u) :
    (∑ a ∈ Finset.univ.filter (fun a:Letter => ¬ goodLetter a w),leftRegular (letter a*w)) =
      leftRegular u := by
  obtain ⟨a,ha,h⟩ := gppw_bad_filter hw
  simp [ha,h]

lemma gppw_children_sum (U:Finset FreeRankTwo) (f:FreeRankTwo→GPPWOp) :
    ∑ u ∈ allChildren U,f u = ∑ v ∈ U,∑ u ∈ children v,f u := by
  unfold allChildren
  rw [Finset.sum_biUnion]
  intro u hu v hv huv
  exact Finset.disjoint_left.mpr (fun w h1 h2 => huv (child_parent_unique h1 h2))

lemma gppw_radial_recurrence (n:ℕ) :
    gppwAdjacency*gppwRadialOp (n+1) =
      gppwRadialOp (n+2)+(if n=0 then (4:ℕ) else 3) • gppwRadialOp n := by
  unfold gppwAdjacency gppwRadialOp
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum,← leftRegular_mul]
  rw [Finset.sum_comm]
  have hsplit (u:FreeRankTwo) :
      (∑ a:Letter,leftRegular (letter a*u)) =
      (∑ a∈Finset.univ.filter (fun a:Letter => goodLetter a u),leftRegular (letter a*u))+
      (∑ a∈Finset.univ.filter (fun a:Letter => ¬ goodLetter a u),leftRegular (letter a*u)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [hsplit,gppw_good_sum]
  rw [Finset.sum_add_distrib,← gppw_children_sum]
  change (∑ g∈wordShell (n+2),leftRegular g)+_ = _
  congr 1
  change ∑ u∈allChildren (wordShell n),∑ a∈Finset.univ.filter (fun a:Letter => ¬goodLetter a u),leftRegular (letter a*u) = _
  rw [gppw_children_sum]
  calc
    _ = ∑ v∈wordShell n, (children v).card • leftRegular v := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.sum_congr rfl (fun w hw => gppw_bad_sum hw),Finset.sum_const]
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [children_card]
      congr 1
      have h := (mem_wordShell n v).mp hv
      have hvn : v=1 ↔ n=0 := by
        rw [← h,FreeGroup.norm_eq_zero]
      split_ifs <;> tauto

lemma gppw_adjacency_star : star gppwAdjacency = gppwAdjacency := by
  unfold gppwAdjacency
  rw [star_sum]
  simp_rw [leftRegular_star,letter_inv]
  let e : Letter ≃ Letter := ⟨flipLetter,flipLetter,flipLetter_flip,flipLetter_flip⟩
  exact e.sum_comp (fun a => leftRegular (letter a))
lemma gppw_adj_norm_le : ‖gppwAdjacency‖≤4 := by
  unfold gppwAdjacency
  calc
    ‖∑ a:Letter,leftRegular (letter a)‖ ≤ ∑ a:Letter,‖leftRegular (letter a)‖ := norm_sum_le _ _
    _ ≤ ∑ a:Letter,(1:ℝ) := Finset.sum_le_sum (fun a ha => (shiftIso (letter a)).norm_toContinuousLinearMap_le)
    _ = 4 := by norm_num [Letter,Fintype.card_prod]

def gppwRadialCoeffs (n:ℕ) : FreeRankTwo →₀ ℂ :=
  ∑ g∈wordShell n,Finsupp.single g 1
@[simp] lemma gppwRadialCoeffs_apply (n:ℕ) (t:FreeRankTwo) :
    gppwRadialCoeffs n t = if t∈wordShell n then 1 else 0 := by
  classical
  unfold gppwRadialCoeffs
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply,Finset.sum_ite_eq']

lemma gppw_groupAlgebraOp_linear : ∃ T : (FreeRankTwo→₀ℂ)→ₗ[ℂ] GPPWOp, ∀ f,T f=groupAlgebraOp f := by
  refine ⟨Finsupp.lsum ℂ (fun g:FreeRankTwo => LinearMap.smulRight (LinearMap.id) (leftRegular g)),?_⟩
  intro f
  rfl

lemma gppwGroupOp_sum {I:Type*} (S:Finset I) (f:I→FreeRankTwo→₀ℂ) :
    groupAlgebraOp (∑ i∈S,f i) = ∑ i∈S,groupAlgebraOp (f i) := by
  obtain ⟨T,hT⟩ := gppw_groupAlgebraOp_linear
  simp_rw [← hT,map_sum]
lemma gppwGroupOp_smul (z:ℂ) (f:FreeRankTwo→₀ℂ) :
    groupAlgebraOp (z•f) = z•groupAlgebraOp f := by
  obtain ⟨T,hT⟩ := gppw_groupAlgebraOp_linear
  simp_rw [← hT,map_smul]

lemma gppwRadialCoeffs_op (n:ℕ) : groupAlgebraOp (gppwRadialCoeffs n)=gppwRadialOp n := by
  unfold gppwRadialCoeffs gppwRadialOp
  rw [gppwGroupOp_sum]
  apply Finset.sum_congr rfl
  intro g hg
  simp [groupAlgebraOp,Finsupp.sum_single_index]

lemma gppwRadialCoeffs_phase (n:ℕ) :
    fourierCoefficients (freePhaseSymbol Complex.I) (gppwRadialCoeffs n) =
      Complex.I^n • gppwRadialCoeffs n := by
  ext t
  rw [fourierCoefficients_apply,Finsupp.smul_apply]
  simp only [gppwRadialCoeffs_apply,smul_eq_mul]
  by_cases ht:t∈wordShell n
  · simp [ht,freePhaseSymbol,(mem_wordShell _ _).mp ht]
  · simp [ht]

lemma gppwRadial_trace (n:ℕ) : groupVectorTrace (gppwRadialOp n) = if n=0 then 1 else 0 := by
  rw [← gppwRadialCoeffs_op,groupVectorTrace_groupAlgebra,gppwRadialCoeffs_apply]
  simp [mem_wordShell,eq_comm]

#print axioms gppw_radial_recurrence
#print axioms gppw_adjacency_star
#print axioms gppw_adj_norm_le
#print axioms gppwRadialCoeffs_phase
#print axioms gppwRadial_trace
end
end R407
