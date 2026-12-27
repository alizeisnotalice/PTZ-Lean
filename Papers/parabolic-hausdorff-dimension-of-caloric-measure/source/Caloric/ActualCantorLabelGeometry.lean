import Caloric.ActualSurvivorMixture

/-! Genuine unique Cantor prefix labels. Supports exactly the real
rescaled Cantor groups used by the source; no artificial nearest
representative or arbitrary output assignment within the contact set. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Real Function Finset

theorem actualSpatialGroup_pairwise_disjoint {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3):
    Pairwise (Disjoint on actualSpatialGroup (k:=k) ρ) := by
  intro e f hef
  change Disjoint (actualSpatialGroup ρ e) (actualSpatialGroup ρ f)
  rw [Set.disjoint_left]
  intro x he hf
  obtain ⟨i,hBefore,hDiff⟩:=distinct_prefix_first_diff hef
  have h:=rescaled_piece_separation (b:=(1/2:ℝ)^18) (by positivity) hρ hρ3 hBefore hDiff
    ((actualSpatialGroup_coordinate e).mp he) ((actualSpatialGroup_coordinate f).mp hf)
  rw [sub_self,abs_zero] at h
  exact (not_lt_of_ge h) (by positivity)

def actualSpatialLabel {k:ℕ}(ρ:ℝ)(x:Spatial 1):Fin k→ Bool := by
  classical
  exact if h:x∈actualRescaledCantor ρ k then Classical.choose (mem_iUnion.mp h) else fun _=>false

lemma actualSpatialLabel_mem {k:ℕ}{ρ:ℝ}{x:Spatial 1}(hx:x∈actualRescaledCantor ρ k):
    x∈actualSpatialGroup ρ (actualSpatialLabel (k:=k) ρ x) := by
  unfold actualSpatialLabel
  rw [dif_pos hx]
  exact Classical.choose_spec (mem_iUnion.mp hx)

lemma actualSpatialLabel_eq {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {x:Spatial 1}{e:Fin k→ Bool}(hx:x∈actualSpatialGroup ρ e):actualSpatialLabel ρ x=e := by
  have hxC:x∈actualRescaledCantor ρ k:=mem_iUnion.mpr ⟨e,hx⟩
  by_contra he
  exact Set.disjoint_left.mp (actualSpatialGroup_pairwise_disjoint hρ hρ3 he)
    (actualSpatialLabel_mem hxC) hx

lemma actualSpatialLabel_measurable {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3):
    Measurable (actualSpatialLabel (k:=k) ρ) := by
  classical
  apply measurable_to_countable'
  intro e
  have hρ1:ρ<1:=by linarith
  have he:{x:Spatial 1|actualSpatialLabel ρ x=e}=
    actualSpatialGroup ρ e∪(if e=(fun _=>false:Fin k→ Bool) then (actualRescaledCantor ρ k)ᶜ else ∅) := by
    ext x
    by_cases hx:x∈actualRescaledCantor ρ k
    · constructor
      · intro h;left
        have hm:=actualSpatialLabel_mem hx
        change actualSpatialLabel ρ x=e at h
        rwa [h] at hm
      · rintro (h|h)
        · exact actualSpatialLabel_eq hρ hρ3 h
        · split_ifs at h <;> simp_all
    · change actualSpatialLabel ρ x=e ↔ x∈_
      unfold actualSpatialLabel
      rw [dif_neg hx]
      have hU:x∉actualSpatialGroup ρ e:=fun h=>hx (mem_iUnion.mpr ⟨e,h⟩)
      by_cases he:e=(fun _=>false:Fin k→ Bool) <;> simp [he,hU,hx,eq_comm]
  change MeasurableSet {x:Spatial 1|actualSpatialLabel ρ x=e}
  rw [he]
  exact (actualSpatialGroup_compact hρ hρ1 e).isClosed.measurableSet.union
    (by split_ifs <;> simp [(actualRescaledCantor_compact hρ hρ1 : IsCompact (actualRescaledCantor ρ k)).isClosed.measurableSet.compl])

end Caloric.Actual
