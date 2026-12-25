import R407.ActualWordBall
namespace R407
open Set Finset
noncomputable section
open Classical
variable {Γ : Type*} [Group Γ] [DecidableEq Γ]

def finiteOverlap (F:Finset Γ) : ℝ := sSup {a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=overlapRatio F U}
def finiteExpansion (F:Finset Γ) : ℝ := sInf {a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=expansionRatio F U}

lemma overlapRatio_le_one (F U:Finset Γ) (hF:F.Nonempty) (hU:U.Nonempty) :
    overlapRatio F U ≤ 1 := by
  obtain ⟨s,hs⟩ := hF
  have hF' : F.Nonempty := ⟨s,hs⟩
  have hsub : (finIntersect F U).image (fun g=>s⁻¹*g) ⊆ U := by
    rintro g hg
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hg
    exact (mem_finIntersect hF').mp hw s hs
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h=>mul_left_cancel h)] at hc
  unfold overlapRatio
  rw [div_le_one (by exact_mod_cast hU.card_pos)]
  exact_mod_cast hc

lemma one_le_expansionRatio (F U:Finset Γ) (hF:F.Nonempty) (hU:U.Nonempty) :
    1 ≤ expansionRatio F U := by
  obtain ⟨s,hs⟩ := hF
  have hsub : U.image (fun g=>s⁻¹*g) ⊆ invMulSet F U := by
    rintro g hg
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hg
    exact mem_invMulSet.mpr ⟨s,hs,w,hw,rfl⟩
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h=>mul_left_cancel h)] at hc
  unfold expansionRatio
  rw [one_le_div (by exact_mod_cast hU.card_pos)]
  exact_mod_cast hc

lemma finiteOverlap_bdd (F:Finset Γ) (hF:F.Nonempty) :
    BddAbove {a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=overlapRatio F U} :=
  ⟨1,by rintro _ ⟨U,hU,rfl⟩; exact overlapRatio_le_one F U hF hU⟩

lemma finiteExpansion_bdd (F:Finset Γ) (hF:F.Nonempty) :
    BddBelow {a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=expansionRatio F U} :=
  ⟨1,by rintro _ ⟨U,hU,rfl⟩; exact one_le_expansionRatio F U hF hU⟩

lemma finiteOverlap_ge (F U:Finset Γ) (hF:F.Nonempty) (hU:U.Nonempty) :
    overlapRatio F U ≤ finiteOverlap F :=
  le_csSup (finiteOverlap_bdd F hF) ⟨U,hU,rfl⟩

lemma finiteOverlap_nonneg (F:Finset Γ) (hF:F.Nonempty) : 0 ≤ finiteOverlap F :=
  (overlapRatio_nonneg F {1}).trans (finiteOverlap_ge F {1} hF (singleton_nonempty _))

lemma finiteExpansion_positive (F:Finset Γ) (hF:F.Nonempty) : 0<finiteExpansion F := by
  have h : 1 ≤ finiteExpansion F := by
    unfold finiteExpansion
    apply le_csInf
      (show ({a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=expansionRatio F U}:Set ℝ).Nonempty from ⟨_,{1},singleton_nonempty _,rfl⟩)
    rintro _ ⟨U,hU,rfl⟩
    exact one_le_expansionRatio F U hF hU
  linarith

lemma finiteExpansion_le (F U:Finset Γ) (hF:F.Nonempty) (hU:U.Nonempty) :
    finiteExpansion F ≤ expansionRatio F U :=
  csInf_le (finiteExpansion_bdd F hF) ⟨U,hU,rfl⟩

lemma finiteExpansion_approx (F:Finset Γ) (hF:F.Nonempty) (ε:ℝ) (hε:0<ε) :
    ∃ U:Finset Γ,U.Nonempty ∧ expansionRatio F U ≤ finiteExpansion F+ε := by
  by_contra! h
  have hl : finiteExpansion F+ε ≤ finiteExpansion F := by
    unfold finiteExpansion
    apply le_csInf
      (show ({a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=expansionRatio F U}:Set ℝ).Nonempty from ⟨_,{1},singleton_nonempty _,rfl⟩)
    rintro _ ⟨U,hU,rfl⟩
    exact (h U hU).le
  linarith

theorem finiteOverlap_reciprocal (F:Finset Γ) (hF:F.Nonempty) :
    finiteOverlap F=(finiteExpansion F)⁻¹ := by
  have h:=overlap_eq_inv_expansion hF (finiteExpansion_positive F hF)
    (fun U hU=>finiteExpansion_le F U hF hU) (fun ε hε=>finiteExpansion_approx F hF ε hε)
  apply le_antisymm
  · unfold finiteOverlap
    apply csSup_le
      (show ({a:ℝ | ∃ U:Finset Γ,U.Nonempty ∧ a=overlapRatio F U}:Set ℝ).Nonempty from ⟨_,{1},singleton_nonempty _,rfl⟩)
    rintro _ ⟨U,hU,rfl⟩
    exact h.1 U hU
  · by_contra! he
    obtain ⟨U,hU,hbound⟩ := h.2 (((finiteExpansion F)⁻¹-finiteOverlap F)/2) (by linarith)
    have := finiteOverlap_ge F U hF hU
    linarith

end
end R407
