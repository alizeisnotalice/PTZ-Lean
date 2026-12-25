import R407.ActualLocalModulus
namespace R407
open Set Filter Topology
noncomputable section
open Classical
lemma finiteOverlap_antitone {F H:Finset FreeRankTwo} (hF:F.Nonempty) (hFH:F ⊆ H) :
    finiteOverlap H ≤ finiteOverlap F := by
  unfold finiteOverlap
  apply csSup_le
  · exact ⟨_,{1},Finset.singleton_nonempty _,rfl⟩
  · rintro _ ⟨U,hU,rfl⟩
    have hH:F.Nonempty:=hF
    have hH':H.Nonempty:=hF.mono hFH
    have hs:finIntersect H U ⊆ finIntersect F U := by
      intro g hg
      rw [mem_finIntersect hF]
      exact fun s hs=>(mem_finIntersect hH').mp hg s (hFH hs)
    have hb : overlapRatio H U ≤ overlapRatio F U := by
      unfold overlapRatio
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hs) (by positivity)
    exact hb.trans (finiteOverlap_ge F U hF hU)

def localC (U:Set FreeRankTwo) : ℝ :=
  sInf {a:ℝ|∃ F:Finset FreeRankTwo,F.Nonempty ∧ (↑F:Set FreeRankTwo) ⊆ U ∧ a=Real.sqrt (localOverlap F)}

lemma localC_bdd (U:Set FreeRankTwo) :
    BddBelow {a:ℝ|∃ F:Finset FreeRankTwo,F.Nonempty ∧ (↑F:Set FreeRankTwo) ⊆ U ∧ a=Real.sqrt (localOverlap F)} :=
  ⟨0,by rintro _ ⟨F,hF,hFU,rfl⟩; exact Real.sqrt_nonneg _⟩

lemma localOverlap_wordBall (R:ℕ) : localOverlap (wordBall R)=((3:ℝ)^R)⁻¹ := by
  rw [localOverlap_eq_finite (wordBall R) (wordBall_nonempty R)]
  exact actual_wordBall_overlap_sup R

theorem localC_wordBall (R:ℕ) :
    localC (wordBall R:Set FreeRankTwo) = (3:ℝ)^(-(R:ℝ)/2) := by
  have h : localC (wordBall R:Set FreeRankTwo)=Real.sqrt (localOverlap (wordBall R)) := by
    apply le_antisymm
    · exact csInf_le (localC_bdd _) ⟨wordBall R,wordBall_nonempty R,subset_rfl,rfl⟩
    · unfold localC
      apply le_csInf
      · exact ⟨_,wordBall R,wordBall_nonempty R,subset_rfl,rfl⟩
      · rintro _ ⟨F,hF,hsub,rfl⟩
        apply Real.sqrt_le_sqrt
        rw [localOverlap_eq_finite _ (wordBall_nonempty R),localOverlap_eq_finite _ hF]
        exact finiteOverlap_antitone hF hsub
  rw [h,localOverlap_wordBall]
  exact cBR_eq R

theorem localC_univ : localC (univ:Set FreeRankTwo)=0 := by
  apply le_antisymm
  · have hab : ∀R:ℕ,localC (univ:Set FreeRankTwo) ≤ cBR R := by
      intro R
      have hh := csInf_le (localC_bdd (univ:Set FreeRankTwo)) (show Real.sqrt (localOverlap (wordBall R)) ∈ 
        {a:ℝ | ∃ F:Finset FreeRankTwo,F.Nonempty ∧ (↑F:Set FreeRankTwo) ⊆ univ ∧ a=Real.sqrt (localOverlap F)} from
        ⟨wordBall R,wordBall_nonempty R,subset_univ _,rfl⟩)
      rw [localOverlap_wordBall] at hh
      exact hh
    exact ge_of_tendsto cBR_tendsto_zero (Eventually.of_forall hab)
  · unfold localC
    apply le_csInf
    · exact ⟨_,{1},Finset.singleton_nonempty _,subset_univ _,rfl⟩
    · rintro _ ⟨F,hF,hsub,rfl⟩
      exact Real.sqrt_nonneg _

/-- All exact numerical constants in V6 Theorem 1.3, on the actual real
matrix action of the explicit free subgroup and actual reduced-word balls. -/
theorem paper_R407_overlap :
    (∀F:Finset FreeRankTwo,F.Nonempty → 
       localOverlap F=finiteOverlap F ∧ localOverlap F=(finiteExpansion F)⁻¹) ∧
    (∀R:ℕ,localOverlap (wordBall R)=((3:ℝ)^R)⁻¹ ∧
      localC (wordBall R:Set FreeRankTwo)=(3:ℝ)^(-(R:ℝ)/2)) ∧
    localC (univ:Set FreeRankTwo)=0 :=
  ⟨fun F hF=>⟨localOverlap_eq_finite F hF,localOverlap_eq_inv_expansion F hF⟩,
    fun R=>⟨localOverlap_wordBall R,localC_wordBall R⟩,localC_univ⟩

end
end R407
