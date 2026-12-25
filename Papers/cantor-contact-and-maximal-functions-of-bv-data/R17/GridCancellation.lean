import R17.ActualGridMeasure
import R17.CancellationExpansion

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def gridScalarDensity {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s:ℝ} (hs:0<s) (p:Fin d→ℤ):ActualDensity (volume:Measure (X d)):=
  ⟨fun y=>tensorHat s p y*f y,
    (tensorHat_lipschitz hs p).continuous.measurable.mul hf,
    hI.norm.mono' ((tensorHat_lipschitz hs p).continuous.measurable.mul hf).aestronglyMeasurable
      (Eventually.of_forall fun y=>by
        rw [norm_mul,Real.norm_of_nonneg (tensorHat_nonneg _ _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by
          unfold tensorHat
          exact prod_le_one (fun i _=>hat_nonneg _) (fun i _=>hat_le_one _)))⟩

def gridFineDensities {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M:ℕ):LatticeIndex d M→ActualDensity (volume:Measure (X d)):=
  fun p=>gridScalarDensity hf hI hs p.1

lemma gridScalar_raw_identity {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M:ℕ)
    (hbox:∀y,f y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)):
    ∀k p y,(rawMultiscaleDensity volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k p).val y=
      tensorHat (physicalScale s₀ k) p.1 y*f y:=by
  intro k
  induction k with
  | zero =>
    intro p y
    simp [rawMultiscaleDensity,gridFineDensities,gridScalarDensity,physicalScale]
  | succ k ih =>
    intro p y
    change (∑q:LatticeIndex d M,actualGridWeight s₀ M k p q*
      (rawMultiscaleDensity volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y)=_
    simp_rw [ih,actualGridWeight,←mul_assoc,←sum_mul]
    by_cases hy:f y=0
    · simp [hy]
    · have Hbox:∀i,|y i|≤ physicalScale s₀ k*(M:ℝ) :=
        fun i=>(hbox y hy i).trans (mul_le_mul_of_nonneg_right
          (by simpa [physicalScale] using (physicalScale_mono hs (l:=0) (k:=k) (by omega)))
          (Nat.cast_nonneg _))
      have H:=actual_finite_refinement (physicalScale_pos hs (k+1)) p.1 (gridBox d M) y
        (fun q hq=>omitted_grid_hat_zero (div_pos (physicalScale_pos hs _) (by norm_num))
          (by rw [physicalScale_succ];exact Hbox) hq)
      rw [physicalScale_succ] at H
      change (∑q∈(gridBox d M).attach,interpolationCoeff (physicalScale s₀ (k+1)) p.1 q.1*
        tensorHat (physicalScale s₀ k) q.1 y)*f y=_
      rw [sum_attach (gridBox d M) (fun q=>interpolationCoeff (physicalScale s₀ (k+1)) p.1 q*
        tensorHat (physicalScale s₀ k) q y),←H]

lemma actualGrid_support_nesting {s₀:ℝ} (hs:0<s₀) {M:ℕ} (k:ℕ)
    (p q:LatticeIndex d M) (h:actualGridWeight s₀ M k p q≠0):
    Function.support (tensorHat (physicalScale s₀ k) q.1)⊆
      Function.support (tensorHat (physicalScale s₀ (k+1)) p.1) := by
  obtain ⟨j,hj⟩:=nonzero_interpolation_child (physicalScale_pos hs (k+1)) h
  have H:=fineHat_support_subset (physicalScale_pos hs (k+1)) p.1 j
  rwa [hj,physicalScale_succ] at H

/-- Exact support of every scalar residual and every zero-mass error
is nested in the actual finite grid's tensor hat support. -/
theorem actualGrid_cancellation_support {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M:ℕ):
    ∀k p,Function.support (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k p).val
      ⊆Function.support (tensorHat (physicalScale s₀ k) p.1) ∧
    Function.support (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k p).val
      ⊆Function.support (tensorHat (physicalScale s₀ k) p.1) := by
  apply cancellation_support
  · intro p y hy
    change tensorHat (physicalScale s₀ 0) p.1 y≠0
    change tensorHat s₀ p.1 y*f y≠0 at hy
    rw [physicalScale,pow_zero,mul_one]
    exact fun h=>hy (by rw [h,zero_mul])
  · exact fun k p q h=>actualGrid_support_nesting hs k p q h

/-- Source §5.1 decomposition with the genuine nonnegative parent-hat
coefficients all the way to the selected finest scale. This is a
pointwise identity for actual measurable integrable signed densities,
and all descendant errors have zero integral by construction. -/
theorem actualGrid_cancellation_expansion {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M:ℕ)
    (hbox:∀y,f y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)) (k:ℕ) (p:LatticeIndex d M) (y:X d):
    tensorHat (physicalScale s₀ k) p.1 y*f y=
      (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k p).val y+
      ∑l∈range (k+1),∑q:LatticeIndex d M,
        tensorHat (physicalScale s₀ k) p.1 (gridCenter (physicalScale s₀ l) q.1)*
        (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) l q).val y := by
  rw [←gridScalar_raw_identity hf hI hs M hbox k p y]
  rw [full_cancellation_expansion]
  congr 1
  apply sum_congr rfl
  intro l hl
  have hle:l≤k:=by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hl
  simp_rw [actualGrid_composedCoeff hs M k l hle]

/-- Genuine total scalar cancellation budget through all N levels.
The initial finest hats cost at most ∫|f|; the actual interpolation
columns sum to one at all levels, including the padded boundary. -/
theorem actualGrid_total_cancellation {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M:ℕ) (hM:0<M) (N:ℕ):
    (∑k∈range (N+1),totalDensityNorm volume
      (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k))+
      totalDensityNorm volume
        (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) N)≤
      ∫y,|f y| ∂volume := by
  refine (full_cancellation_budget volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M)
    (fun _ _ _=>interpolationCoeff_nonneg _ _ _) (actualGridWeight_columns hs hM) N).trans ?_
  unfold totalDensityNorm gridFineDensities gridScalarDensity
  simp_rw [abs_mul,abs_of_nonneg (tensorHat_nonneg _ _ _)]
  have hfi (p:LatticeIndex d M):Integrable (fun y=>tensorHat s₀ p.1 y*|f y|) volume:=
    (gridScalarDensity hf.abs hI.abs hs p.1).integrable_val
  rw [←integral_finset_sum _ (fun p _=>hfi p)]
  apply integral_mono (integrable_finset_sum _ (fun p _=>hfi p)) hI.abs
  intro y
  change (∑p:LatticeIndex d M,tensorHat s₀ p.1 y*|f y|)≤|f y|
  rw [←sum_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  change (∑p∈(gridBox d M).attach,tensorHat s₀ p.1 y)≤1
  rw [sum_attach (gridBox d M) (fun p=>tensorHat s₀ p y)]
  exact finite_tensorHats_subpartition _ _ _

end
end R17
