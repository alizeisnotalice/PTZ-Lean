import R367.ActualKernelBlock
import R367.ActualMasks
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
universe u
variable {X : Type u} [MeasurableSpace X]
variable (σ : Measure X) [SFinite σ] (T : X→ℝ)
variable {w : ℝ→ℝ} [IsFiniteMeasure (timeEnergy w)]
variable (D : ℝ) (K : X×X→ℂ)

def hsBudget : ℝ≥0∞ :=
  ENNReal.ofReal (D^2) * ENNReal.ofReal Real.pi * (timeEnergy w) univ

lemma split_hs_bound (hT : Measurable T) (hw : Measurable w) (hw0 : ∀ t,0≤w t)
    (hMarginal : Measure.map T σ = timeWeight w)
    (hK : Measurable K)
    (hdom : ∀ z:X×X, T z.1≠T z.2→‖K z‖^2≤D^2*|T z.2-T z.1|⁻¹) (n : ℕ) :
    (∫⁻ z in pairSplit (timeEnergy w) T n, ‖K z‖ₑ^2 ∂σ.prod σ) ≤ hsBudget (w:=w) D := by
  let μ := timeEnergy w
  let S (i:ℕ) := pairLeft T (w:=w) n i
  let R (i:ℕ) := pairRight T (w:=w) n i
  have hS (i:ℕ) : MeasurableSet (S i) := (spaceCell_measurable T hT _ _).prod (spaceCell_measurable T hT _ _)
  have hR (i:ℕ) : MeasurableSet (R i) := (spaceCell_measurable T hT _ _).prod (spaceCell_measurable T hT _ _)
  change (∫⁻ z in pairSplit μ T n, ‖K z‖ₑ^2 ∂σ.prod σ) ≤ _
  rw [split_union]
  change (∫⁻ z in ⋃ i∈range (2^n), S i∪R i, ‖K z‖ₑ^2 ∂σ.prod σ) ≤ _
  rw [lintegral_biUnion_finset (t:=fun i=>S i∪R i)
    (fun i _ j _ hij=>split_blocks_pairwise μ T n hij)
    (fun i _=>(hS i).union (hR i))]
  have hsplit (i : ℕ) : (∫⁻ z in S i∪R i,‖K z‖ₑ^2 ∂σ.prod σ) =
      (∫⁻ z in S i,‖K z‖ₑ^2 ∂σ.prod σ) + ∫⁻ z in R i,‖K z‖ₑ^2 ∂σ.prod σ :=
    lintegral_union (hR i) (split_block_disjoint μ T n i)
  simp_rw [hsplit]
  calc
    _ ≤ ∑ _i∈range (2^n), (blockBound (w:=w) D n + blockBound (w:=w) D n) := by
      apply Finset.sum_le_sum
      intro i hi
      exact add_le_add
        (actual_left_block_hs σ T hT hw hw0 hMarginal D K hdom n i (mem_range.1 hi))
        (actual_right_block_hs σ T hT hw hw0 hMarginal D K hK hdom n i (mem_range.1 hi))
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
        blockBound,hsBudget,← two_mul]
      have hhalf : 2*ENNReal.ofReal (Real.pi/2) = ENNReal.ofReal Real.pi := by
        rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
        congr 1; ring
      have hinv : (2:ℝ≥0∞)^n * ((2:ℝ≥0∞)^n)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by simp) (by simp)
      rw [div_eq_mul_inv]
      calc
        (2:ℝ≥0∞)^n * (2*(ENNReal.ofReal (D^2)*ENNReal.ofReal (Real.pi/2) * ((timeEnergy w) univ * ((2:ℝ≥0∞)^n)⁻¹)))
          = ((2:ℝ≥0∞)^n * ((2:ℝ≥0∞)^n)⁻¹) * (ENNReal.ofReal (D^2)*(2*ENNReal.ofReal (Real.pi/2))*(timeEnergy w) univ) := by ac_rfl
        _ = _ := by rw [hinv,hhalf,one_mul]

def earlyKernel (m : ℕ) : X×X→ℂ :=
  (pairSame (timeEnergy w) T m)ᶜ.indicator K

lemma earlyKernel_measurable (hT : Measurable T) (hK : Measurable K) (m : ℕ) :
    Measurable (earlyKernel T (w:=w) K m) :=
  hK.indicator (same_measurable _ T hT m).compl

/-- Genuine L² kernel energy of the union of all depths before m, not a
postulated sequence norm. -/
theorem early_kernel_hs (hT : Measurable T) (hw : Measurable w) (hw0 : ∀ t,0≤w t)
    (hMarginal : Measure.map T σ = timeWeight w) (hK : Measurable K)
    (hdom : ∀ z:X×X, T z.1≠T z.2→‖K z‖^2≤D^2*|T z.2-T z.1|⁻¹) (m : ℕ) :
    (∫⁻ z,‖earlyKernel T (w:=w) K m z‖ₑ^2 ∂σ.prod σ) ≤ (m:ℝ≥0∞)*hsBudget (w:=w) D := by
  let μ := timeEnergy w
  unfold earlyKernel
  have heq : (fun z:X×X=>‖((pairSame μ T m)ᶜ.indicator K) z‖ₑ^2) =
      (pairSame μ T m)ᶜ.indicator (fun z=>‖K z‖ₑ^2) := by
    funext z; by_cases hz : z∈(pairSame μ T m)ᶜ <;> simp [hz]
  rw [heq,lintegral_indicator (same_measurable μ T hT m).compl,complement_same_eq_union,
    lintegral_biUnion_finset (fun i _ j _ hij=>split_pairwise μ T hij)
      (fun i _=>split_measurable μ T hT i)]
  calc
    _ ≤ ∑ _i∈range m, hsBudget (w:=w) D :=
      Finset.sum_le_sum fun i _=>split_hs_bound σ T D K hT hw hw0 hMarginal hK hdom i
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

end
end R367
