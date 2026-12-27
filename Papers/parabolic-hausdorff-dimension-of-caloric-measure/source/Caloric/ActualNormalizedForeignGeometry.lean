import Caloric.ActualNormalizedSiblingGeometry
import Caloric.ActualSpatialSharpForeignSeparation
import Caloric.ActualContractionBudget

/-! Actual sharp parent separation, finite full representative array
and its isolated/foreign decomposition. Consume the primary exact
G=b/ρ−1 theorem on the literal physical label geometry. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Finset
set_option maxHeartbeats 1200000

def actualNormalizedRepresentativeArray (k:ℕ)(ρ:ℝ):Set (Spatial 1):=
  Set.range (actualNormalizedCantorRep (k:=k) ρ)

def actualNormalizedForeignArray {k:ℕ}(ρ:ℝ)(e:Fin (k+1)→Bool):Set (Spatial 1):=
  {x|∃f:Fin (k+1)→Bool,(actualBinaryWordSplit k f).1≠(actualBinaryWordSplit k e).1∧
    actualNormalizedCantorRep ρ f=x}

theorem actualNormalizedRepresentativeArray_compact (k:ℕ)(ρ:ℝ):
    IsCompact (actualNormalizedRepresentativeArray k ρ):=(Set.finite_range _).isCompact

theorem actualNormalizedForeignArray_compact {k:ℕ}(ρ:ℝ)(e:Fin (k+1)→Bool):
    IsCompact (actualNormalizedForeignArray ρ e):=by
  apply Set.Finite.isCompact
  apply Set.Finite.subset (Set.finite_range (actualNormalizedCantorRep (k:=k+1) ρ))
  rintro x ⟨f,_,hf⟩
  exact ⟨f,hf⟩

theorem actualNormalizedSibling_parent_mem {k:ℕ}(ρ:ℝ)(e:Fin (k+1)→Bool)
    {x:Spatial 1}(hx:x∈actualNormalizedSibling ρ e):
    ∃f:Fin (k+1)→Bool,(actualBinaryWordSplit k f).1=(actualBinaryWordSplit k e).1∧
      x=actualNormalizedCantorRep ρ f:=by
  change x=actualNormalizedCantorRep ρ (actualCantorChild (actualBinaryWordSplit k e).1 false)∨
    x=actualNormalizedCantorRep ρ (actualCantorChild (actualBinaryWordSplit k e).1 true) at hx
  rcases hx with h|h
  · exact ⟨actualCantorChild (actualBinaryWordSplit k e).1 false,by simp [actualCantorChild],h⟩
  · exact ⟨actualCantorChild (actualBinaryWordSplit k e).1 true,by simp [actualCantorChild],h⟩

theorem actualNormalizedRep_array_split {k:ℕ}(ρ:ℝ)(e:Fin (k+1)→Bool):
    actualNormalizedSibling ρ e∪actualNormalizedForeignArray ρ e=
      actualNormalizedRepresentativeArray (k+1) ρ:=by
  ext x
  constructor
  · rintro (h|h)
    · obtain ⟨f,_,hf⟩:=actualNormalizedSibling_parent_mem ρ e h
      exact ⟨f,hf.symm⟩
    · obtain ⟨f,_,hf⟩:=h
      exact ⟨f,hf⟩
  · rintro ⟨f,rfl⟩
    by_cases hf:(actualBinaryWordSplit k f).1=(actualBinaryWordSplit k e).1
    · left
      have he:actualCantorChild (actualBinaryWordSplit k e).1 (actualBinaryWordSplit k f).2=f:=by
        rw [←hf]
        exact (actualBinaryWordSplit k).symm_apply_apply f
      change actualNormalizedCantorRep ρ f=actualNormalizedCantorRep ρ (actualCantorChild (actualBinaryWordSplit k e).1 false)∨
        actualNormalizedCantorRep ρ f=actualNormalizedCantorRep ρ (actualCantorChild (actualBinaryWordSplit k e).1 true)
      cases hb:(actualBinaryWordSplit k f).2
      · left
        rw [hb] at he
        rw [he]
      · right
        rw [hb] at he
        rw [he]
    · exact Or.inr ⟨f,hf,rfl⟩

/-- Use the independently verified exact parent gap on the literal
normalized label geometry; avoid a duplicate proof and the coarse
half-separation. -/
theorem actualNormalized_foreign_parent_gap {k:ℕ}{ρ:ℝ}
    (hρ:0<ρ)(hρ3:ρ≤1/3)
    {e f:Fin (k+1)→Bool}(hef:(actualBinaryWordSplit k e).1≠(actualBinaryWordSplit k f).1)
    {x y:Spatial 1}(hx:x∈actualSpatialGroup ρ e)(hy:y∈actualSpatialGroup ρ f):
    (1/2:ℝ)^18/ρ-1≤|x 0-y 0|:=by
  have hB:(1/2:ℝ)^18≤1-ρ:=by norm_num;linarith
  have hParent:∃j:Fin (k+1),j.val<(k+1)-1∧e j≠f j:=by
    by_contra hn
    apply hef
    funext j
    change e j.castSucc=f j.castSucc
    by_contra h
    exact hn ⟨j.castSucc,by simpa using j.isLt,h⟩
  exact actual_foreign_parent_separation (b:=(1/2:ℝ)^18) (by norm_num) hρ hρ3 hB hParent
    ((actualSpatialGroup_coordinate e).mp hx) ((actualSpatialGroup_coordinate f).mp hy)

theorem actualNormalized_foreign_array_gap {k M:ℕ}(hM:19≤M)(e:Fin (k+1)→Bool):
    ∀x∈actualNormalizedSibling (contractRho M) e,∀y∈actualNormalizedForeignArray (contractRho M) e,
      contractG M≤|y 0-x 0|:=by
  have hρ:0<contractRho M:=by unfold contractRho;positivity
  have hρ3:contractRho M≤1/3:=by
    have h:=pow_le_pow_of_le_one (by norm_num:0≤(2:ℝ)⁻¹) (by norm_num:(2:ℝ)⁻¹≤1) hM
    unfold contractRho
    exact h.trans (by norm_num)
  intro x hx y hy
  obtain ⟨f,hf,hx'⟩:=actualNormalizedSibling_parent_mem _ _ hx
  obtain ⟨g,hg,hy'⟩:=hy
  rw [hx',←hy']
  unfold contractG contractB
  have hSep: (actualBinaryWordSplit k g).1≠(actualBinaryWordSplit k f).1:=by rw [hf];exact hg
  have h:=actualNormalized_foreign_parent_gap hρ hρ3 hSep
    (actualNormalizedCantorRep_group hρ (by linarith) g)
    (actualNormalizedCantorRep_group hρ (by linarith) f)
  simpa only [one_div] using h

end Caloric.Actual
