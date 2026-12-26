import R427.ExactHardyProfile
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
 [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

variable (F : ℂ→(E→L[ℂ] W)) (hF : DifferentiableOn ℂ F unitDisk)
  (B : ℝ) (hB : 0≤B) (hbound : ∀ z∈unitDisk,‖F z‖≤B)
def hardyOpProduct (u : L2Seq E) (z : ℂ) : W := F z (hardyEval u z)
include hF in
lemma hardyOpProduct_diff (u : L2Seq E) : DifferentiableOn ℂ (hardyOpProduct F u) unitDisk :=
  hF.clm_apply (hardyEval_diff u)
include hF hB hbound in
lemma hardyOpProduct_coeff_bound (u : L2Seq E) :
    Summable (fun n=>‖vectorTaylorCoeff (hardyOpProduct F u) n‖^2) ∧
      ∑' n,‖vectorTaylorCoeff (hardyOpProduct F u) n‖^2≤B^2*‖u‖^2 := by
  let g := hardyOpProduct F u
  let f := hardyEval u
  have hg := hardyOpProduct_diff F hF u
  have hf := hardyEval_diff u
  apply radial_circle_bound_coeff_le hg
  intro r hr0 hr1
  have H : ‖vectorCircleL2Map (vectorCircleTrace g hr0 hr1 hg)‖^2≤
      B^2*‖vectorCircleL2Map (vectorCircleTrace f hr0 hr1 hf)‖^2 := by
    rw [vector_circle_norm_sq,vector_circle_norm_sq,← integral_const_mul]
    apply integral_mono
    · exact ((vectorCircleTrace g hr0 hr1 hg).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((continuous_const.mul ((vectorCircleTrace f hr0 hr1 hf).continuous.norm.pow 2))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro x
      have hx : circlePoint r x∈unitDisk := (mem_unitDisk_iff _).2 (by rw [norm_circlePoint r hr0]; exact hr1)
      change ‖F (circlePoint r x) (f (circlePoint r x))‖^2≤B^2*‖f (circlePoint r x)‖^2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((F _).le_of_opNorm_le (hbound _ hx) _) 2
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have Hf := vector_Hardy_circle_energy hf hr0 hr1
  rw [← Hf.tsum_eq,l2Seq_norm_sq]
  change ∑' n,‖vectorTaylorCoeff (hardyEval u) n‖^2*r^(2*n)≤_
  simp_rw [hardyEval_coeff]
  simp only [hardyEval_coeff] at Hf
  exact Hf.summable.tsum_le_tsum (fun n=>mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0 hr1.le)) (l2Seq_summable u)

def hardyOpVec (u : L2Seq E) : L2Seq W := l2Seq_ofSummable (vectorTaylorCoeff (hardyOpProduct F u))
  (hardyOpProduct_coeff_bound F hF B hB hbound u).1
lemma hardyOpVec_norm (u : L2Seq E) : ‖hardyOpVec F hF B hB hbound u‖≤B*‖u‖ := by
  have H := (hardyOpProduct_coeff_bound F hF B hB hbound u).2
  have H' : ‖hardyOpVec F hF B hB hbound u‖^2≤(B*‖u‖)^2 := by
    rw [l2Seq_norm_sq,mul_pow]
    exact H
  nlinarith [mul_nonneg hB (norm_nonneg u),norm_nonneg (hardyOpVec F hF B hB hbound u)]
lemma hardyOpVec_eval (u : L2Seq E) (z : unitDisk) :
    hardyEval (hardyOpVec F hF B hB hbound u) z.1=F z.1 (hardyEval u z.1) :=
  (vector_taylor_hasSum (hardyOpProduct_diff F hF u) z.prop).tsum_eq

/-- Construction of the actual bounded Hardy multiplication operator for
every norm-analytic bounded row. -/
def actualHardyOperatorMultiplier : L2Seq E→L[ℂ] L2Seq W :=
  (show L2Seq E→ₗ[ℂ] L2Seq W from
    { toFun:=hardyOpVec F hF B hB hbound
      map_add':=by
        intro u v
        apply hardyEval_injective
        intro z hz
        rw [hardyEval_add (hardyOpVec F hF B hB hbound u) (hardyOpVec F hF B hB hbound v) ⟨z,hz⟩,
          hardyOpVec_eval F hF B hB hbound (u+v) ⟨z,hz⟩,
          hardyOpVec_eval F hF B hB hbound u ⟨z,hz⟩,hardyOpVec_eval F hF B hB hbound v ⟨z,hz⟩,
          hardyEval_add u v ⟨z,hz⟩,map_add]
      map_smul':=by
        intro a u
        apply hardyEval_injective
        intro z hz
        rw [RingHom.id_apply,hardyEval_smul a (hardyOpVec F hF B hB hbound u) ⟨z,hz⟩,
          hardyOpVec_eval F hF B hB hbound (a • u) ⟨z,hz⟩,hardyOpVec_eval F hF B hB hbound u ⟨z,hz⟩,
          hardyEval_smul a u ⟨z,hz⟩,map_smul] }).mkContinuous B (hardyOpVec_norm F hF B hB hbound)
lemma actualHardyOperatorMultiplier_norm : ‖actualHardyOperatorMultiplier F hF B hB hbound‖≤B :=
  ContinuousLinearMap.opNorm_le_bound _ hB (hardyOpVec_norm F hF B hB hbound)
lemma actualHardyOperatorMultiplier_eval : ∀ u : L2Seq E,∀ z : unitDisk, hardyEval (actualHardyOperatorMultiplier F hF B hB hbound u) z.1=F z.1 (hardyEval u z.1) :=
  hardyOpVec_eval F hF B hB hbound

end
end R427
