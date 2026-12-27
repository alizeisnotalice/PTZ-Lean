import Caloric.JWTreeQuantitative

/-! Genuine unrestricted countable Hausdorff content. This is
Mathlib's Hausdorff-measure cover formula with the upper-diameter
restriction removed. We compare it directly to the full binary-tree
capacity and obtain normalized growth controlled by reciprocal
Hausdorff content, not merely an existential constant. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators Classical
namespace Caloric.JWFrostman
open Set Filter MeasureTheory Metric Finset Encodable

def jwHausdorffContent {X : Type*} [EMetricSpace X] (s : ℝ) (E : Set X) :
    ℝ≥0∞ :=
  ⨅ (S : ℕ→Set X) (_ : E⊆⋃ n,S n),
    ∑' n,⨆ _ : (S n).Nonempty, ediam (S n)^s

theorem jwHausdorffContent_le_countable_cover {X I : Type*}
    [EMetricSpace X] [Countable I] (s : ℝ) (E : Set X)
    (S : I→Set X) (hCover : E⊆⋃ i,S i) :
    jwHausdorffContent s E≤∑' i,ediam (S i)^s := by
  letI : Encodable I := Encodable.ofCountable I
  set U : ℕ→Set X := fun j=>⋃ b∈Encodable.decode₂ I j,S b
  have hU : E⊆⋃ j,U j := by
    dsimp [U]
    rwa [iUnion_decode₂]
  unfold jwHausdorffContent
  refine (iInf_le_of_le U (iInf_le _ hU)).trans ?_
  calc
    (∑'j : ℕ,⨆ _ : (U j).Nonempty,ediam (U j)^s) =
      ∑' i : I,⨆ _ : (S i).Nonempty,ediam (S i)^s :=
        tsum_iUnion_decode₂ (fun A : Set X=>⨆ _ : A.Nonempty,ediam A^s)
          (by simp) _
    _≤_ := tsum_le_tsum fun _=>iSup_le fun _=>le_rfl

theorem jwHausdorffContent_le_binary_capacity {D : ℕ}
    (E : Set (Param D)) (hE : E⊆unitCube D) (t : NNReal) :
    jwHausdorffContent (t:ℝ) E≤capacity (frostWeight t) (binaryPoint ⁻¹' E) := by
  unfold capacity
  apply le_iInf
  intro T
  apply le_iInf
  intro hT
  let S (v : ↥T) : Set (Param D) := binaryPoint '' nodeCylinder v.val
  have hCov : E⊆⋃ v,S v := by
    intro x hx
    obtain ⟨ω,hω⟩:=binaryPoint_surj (hE hx)
    have hωE : ω∈binaryPoint ⁻¹' E := by
      change binaryPoint ω∈E
      rwa [hω]
    obtain ⟨v,hv⟩:=mem_iUnion.mp (hT hωE)
    obtain ⟨hvT,hvω⟩:=mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨⟨v,hvT⟩,⟨ω,hvω,hω⟩⟩
  calc
    _≤∑' v : ↥T,ediam (S v)^(t:ℝ):=
      jwHausdorffContent_le_countable_cover _ _ S hCov
    _≤∑' v : ↥T,(frostWeight t)^v.val.1:=ENNReal.tsum_le_tsum fun v=>by
      rw [frostWeight_pow]
      exact ENNReal.rpow_le_rpow (binaryCylinder_diam v.val) t.coe_nonneg
    _=coverCost (frostWeight t) T:=by
      unfold coverCost
      rw [_root_.tsum_subtype T (fun v:Node D=>(frostWeight t)^v.1)]
      rfl

/-- Genuine compact-set quantitative Frostman bound, using the sup
metric on the finite-dimensional parameter cube. The logarithmic
energy in Euclidean metric is reached by the separate norm-comparison
and pushforward step (not by identifying inequivalent metrics). -/
theorem compact_frostman_content_exact {D : ℕ}
    (E : Set (Param D)) (hE : IsCompact E) (hCube : E⊆unitCube D)
    (t : NNReal) (hC : 0<jwHausdorffContent (t:ℝ) E) :
    ∃σ:Measure (Param D),IsProbabilityMeasure σ∧σ Eᶜ=0∧
      ∀x:Param D,∀r:ℝ,0<r→σ (ball x r)≤
        (1+(jwHausdorffContent (t:ℝ) E)⁻¹*
          (7:ℝ≥0∞)^D*(2:ℝ≥0∞)^(t:ℝ))*ENNReal.ofReal (r^(t:ℝ)):=by
  have hle:=jwHausdorffContent_le_binary_capacity E hCube t
  obtain ⟨σ,hσ,hNull,hGrowth⟩:=compact_binary_frostman_exact E hE hCube t (hC.trans_le hle)
  refine ⟨σ,hσ,hNull,fun x r hr=>(hGrowth x r hr).trans ?_⟩
  have hInv:=ENNReal.inv_le_inv.mpr hle
  gcongr

#print axioms jwHausdorffContent_le_countable_cover
#print axioms jwHausdorffContent_le_binary_capacity
#print axioms compact_frostman_content_exact
end Caloric.JWFrostman
