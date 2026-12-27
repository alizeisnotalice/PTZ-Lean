import Caloric.ActualCantorLabelGeometry
import Caloric.ActualFullPhaseRow

/-! Genuine unique Cantor prefix labels. Supports exactly the real
rescaled Cantor groups used by the source; no artificial nearest
representative or arbitrary output assignment within the contact set. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Real Function Finset

/-- Any finite actual contact on the whole Cantor target contributes
to one and only one genuine group. This is the exact counting-measure
label decomposition used in the source column bound. -/
lemma fullGroupHitTest_sum_labels {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (Ω:Set (SpaceTime 1))(s:ℝ)(x:Spatial 1)(g:ℝ→ℝ≥0∞)(p:SpatialPath 1):
    fullGroupHitTest Ω (actualRescaledCantor ρ k) s x g p=
      ∑e:Fin k→ Bool,fullGroupHitTest Ω (actualSpatialGroup ρ e) s x g p := by
  classical
  let τ:=exitTime .forward Ω (x,timeMake s) p
  let y:=(exitPoint .forward Ω (x,timeMake s) p).1
  unfold fullGroupHitTest
  change (if τ≠⊤∧y∈actualRescaledCantor ρ k then g (s+τ.toReal) else 0)=
    ∑e:Fin k→ Bool,if τ≠⊤∧y∈actualSpatialGroup ρ e then g (s+τ.toReal) else 0
  by_cases hf:τ≠⊤
  · by_cases hy:y∈actualRescaledCantor ρ k
    · let e:=actualSpatialLabel (k:=k) ρ y
      have he:y∈actualSpatialGroup ρ e:=actualSpatialLabel_mem hy
      rw [if_pos ⟨hf,hy⟩,sum_eq_single e]
      · rw [if_pos ⟨hf,he⟩]
      · intro f hfU hfe
        rw [if_neg (fun h=>Set.disjoint_left.mp (actualSpatialGroup_pairwise_disjoint hρ hρ3 hfe) h.2 he)]
      · simp
    · rw [if_neg (fun h=>hy h.2)]
      exact (sum_eq_zero fun e _=>if_neg (fun h=>hy (mem_iUnion.mpr ⟨e,h.2⟩))).symm
  · simp [hf]

end Caloric.Actual
