import R427.GeneralProfile
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma hardyEval_diff (u : L2Seq E) : DifferentiableOn ℂ (hardyEval u) unitDisk := by
  let P := fun (K : ℕ) (z : ℂ)=>∑ n∈range K,z^n • u n
  refine disk_uniform_limit _ P (fun K=> (Differentiable.sum (fun n _=>
    (differentiable_id.pow n).smul (differentiable_const (u n)))).differentiableOn) ?_
  intro R hR hR1 ε hε
  have hT := ((tendsto_pow_atTop_nhds_zero_of_lt_one hR.le hR1).mul_const (‖u‖*(1-R)⁻¹))
  rw [zero_mul] at hT
  filter_upwards [hT.eventually (Iio_mem_nhds hε)] with K hK z hz
  have hzD : z∈unitDisk := (mem_unitDisk_iff _).2 (hz.trans_lt hR1)
  have hs := hardyEval_norm_summable u ⟨z,hzD⟩
  have he : hardyEval u z-P K z=∑' n,z^(n+K) • u (n+K) := by
    have H := hs.of_norm.sum_add_tsum_nat_add K
    change P K z+∑' n,z^(n+K) • u (n+K)=hardyEval u z at H
    rw [← H,add_sub_cancel_left]
  rw [he]
  have H : Summable (fun n : ℕ=>‖z^(n+K) • u (n+K)‖) := (summable_nat_add_iff K).2 hs
  refine (norm_tsum_le_tsum_norm H).trans_lt ?_
  have hg : Summable (fun n : ℕ=>R^n*(R^K*‖u‖)) :=
    (summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs,abs_of_pos hR] using hR1)).mul_right _
  have H' := H.tsum_le_tsum (g:=fun n=>R^n*(R^K*‖u‖)) (fun n=>by
    rw [norm_smul,norm_pow]; dsimp only; rw [← mul_assoc,← pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) (lp.norm_apply_le_norm (by norm_num) u _) (norm_nonneg _) (by positivity)) hg
  rw [tsum_mul_right,tsum_geometric_of_lt_one hR.le hR1] at H'
  exact H'.trans_lt (by convert hK using 1; ring)

lemma hardyEval_coeff (u : L2Seq E) (n : ℕ) : vectorTaylorCoeff (hardyEval u) n=u n := by
  apply ext_inner_left ℂ
  intro v
  let L := innerSL ℂ v
  have he := scalar_series_unique (fun k=>L (vectorTaylorCoeff (hardyEval u) k)) (fun k=>L (u k))
    (fun z=>L (hardyEval u z)) ?_ ?_
  · exact congrFun he n
  · intro z hz
    simpa [map_smul,smul_eq_mul,mul_comm] using L.hasSum (vector_taylor_hasSum (hardyEval_diff u) hz)
  · intro z hz
    simpa [map_smul,smul_eq_mul,mul_comm] using L.hasSum (hardyEval_hasSum u ⟨z,hz⟩)
lemma hardyEval_injective {u v : L2Seq E} (h : ∀ z∈unitDisk,hardyEval u z=hardyEval v z) : u=v := by
  apply lp.ext; funext n
  apply ext_inner_left ℂ
  intro a
  let L := innerSL ℂ a
  have he := scalar_series_unique (fun k=>L (u k)) (fun k=>L (v k)) (fun z=>L (hardyEval u z)) ?_ ?_
  · exact congrFun he n
  · intro z hz
    simpa [map_smul,smul_eq_mul,mul_comm] using L.hasSum (hardyEval_hasSum u ⟨z,hz⟩)
  · intro z hz
    change HasSum (fun n=>L (v n)*z^n) (L (hardyEval u z))
    rw [h z hz]
    simpa [map_smul,smul_eq_mul,mul_comm] using L.hasSum (hardyEval_hasSum v ⟨z,hz⟩)

lemma hardyEval_add (u v : L2Seq E) (z : unitDisk) :
    hardyEval (u+v) z.1=hardyEval u z.1+hardyEval v z.1 := by
  have H := (hardyEval_hasSum u z).add (hardyEval_hasSum v z)
  exact (hardyEval_hasSum (u+v) z).unique (H.congr_fun (fun n=>by simp [lp.coeFn_add,smul_add]))
lemma hardyEval_smul (a : ℂ) (u : L2Seq E) (z : unitDisk) :
    hardyEval (a • u) z.1=a • hardyEval u z.1 := by
  let T := (a • ContinuousLinearMap.id ℂ E)
  have H := T.hasSum (hardyEval_hasSum u z)
  change HasSum (fun n=>a • (z.1^n • u n)) (a • hardyEval u z.1) at H
  exact (hardyEval_hasSum (a • u) z).unique (H.congr_fun (fun n=>by rw [lp.coeFn_smul,Pi.smul_apply,smul_comm]))

lemma radial_circle_bound_coeff_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {g : ℂ→W} (hg : DifferentiableOn ℂ g unitDisk) {B : ℝ}
    (hB : ∀ r : ℝ,∀ hr0 : 0≤r,∀ hr1 : r < 1,‖vectorCircleL2Map (vectorCircleTrace g hr0 hr1 hg)‖^2≤B) :
    Summable (fun n=>‖vectorTaylorCoeff g n‖^2) ∧ ∑' n,‖vectorTaylorCoeff g n‖^2≤B := by
  let a := fun n=>‖vectorTaylorCoeff g n‖^2
  have hfin : ∀ K,∑ n∈range K,a n≤B := by
    intro K
    have hR : ∀ r : ℝ,0 ≤ r → r < 1 →  ∑ n∈range K,a n*r^(2*n)≤B := by
      intro r hr0 hr1
      have H := vector_Hardy_circle_energy hg hr0 hr1
      exact (H.summable.sum_le_tsum (range K) (fun n _=>mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _))).trans
        (H.tsum_eq.le.trans (hB r hr0 hr1))
    let r : ℕ→ℝ := fun k=>1-(1/2:ℝ)^k
    have hr : Tendsto r atTop (𝓝 1) := by
      have H := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)
      simpa [r] using tendsto_const_nhds.sub H
    let P : ℝ→ℝ := fun r=>∑ n∈range K,a n*r^(2*n)
    have hP : Continuous P := by unfold P; fun_prop
    have hbound : ∀ k,P (r k)≤B := fun k=>hR (r k)
      (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) (sub_lt_self _ (pow_pos (by norm_num) _))
    simpa [P] using le_of_tendsto (hP.continuousAt.tendsto.comp hr) (Eventually.of_forall hbound)
  exact ⟨summable_of_sum_range_le (fun _=>sq_nonneg _) hfin,Real.tsum_le_of_sum_range_le (fun _=>sq_nonneg _) hfin⟩

variable (F : ℂ→(E→L[ℂ] ℂ)) (hF : DifferentiableOn ℂ F unitDisk)
  (B : ℝ) (hB : 0≤B) (hbound : ∀ z∈unitDisk,‖F z‖≤B)
def hardyRowProduct (u : L2Seq E) (z : ℂ) : ℂ := F z (hardyEval u z)
include hF in
lemma hardyRowProduct_diff (u : L2Seq E) : DifferentiableOn ℂ (hardyRowProduct F u) unitDisk :=
  hF.clm_apply (hardyEval_diff u)
include hF hB hbound in
lemma hardyRowProduct_coeff_bound (u : L2Seq E) :
    Summable (fun n=>‖vectorTaylorCoeff (hardyRowProduct F u) n‖^2) ∧
      ∑' n,‖vectorTaylorCoeff (hardyRowProduct F u) n‖^2≤B^2*‖u‖^2 := by
  let g := hardyRowProduct F u
  let f := hardyEval u
  have hg := hardyRowProduct_diff F hF u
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

def hardyRowVec (u : L2Seq E) : L2Seq ℂ := l2Seq_ofSummable (vectorTaylorCoeff (hardyRowProduct F u))
  (hardyRowProduct_coeff_bound F hF B hB hbound u).1
lemma hardyRowVec_norm (u : L2Seq E) : ‖hardyRowVec F hF B hB hbound u‖≤B*‖u‖ := by
  have H := (hardyRowProduct_coeff_bound F hF B hB hbound u).2
  have H' : ‖hardyRowVec F hF B hB hbound u‖^2≤(B*‖u‖)^2 := by
    rw [l2Seq_norm_sq,mul_pow]
    exact H
  nlinarith [mul_nonneg hB (norm_nonneg u),norm_nonneg (hardyRowVec F hF B hB hbound u)]
lemma hardyRowVec_eval (u : L2Seq E) (z : unitDisk) :
    hardyEval (hardyRowVec F hF B hB hbound u) z.1=F z.1 (hardyEval u z.1) :=
  (vector_taylor_hasSum (hardyRowProduct_diff F hF u) z.prop).tsum_eq

/-- Construction of the actual bounded Hardy multiplication operator for
every norm-analytic bounded row. -/
def actualHardyRowMultiplier : L2Seq E→L[ℂ] L2Seq ℂ :=
  (show L2Seq E→ₗ[ℂ] L2Seq ℂ from
    { toFun:=hardyRowVec F hF B hB hbound
      map_add':=by
        intro u v
        apply hardyEval_injective
        intro z hz
        rw [hardyEval_add (hardyRowVec F hF B hB hbound u) (hardyRowVec F hF B hB hbound v) ⟨z,hz⟩,
          hardyRowVec_eval F hF B hB hbound (u+v) ⟨z,hz⟩,
          hardyRowVec_eval F hF B hB hbound u ⟨z,hz⟩,hardyRowVec_eval F hF B hB hbound v ⟨z,hz⟩,
          hardyEval_add u v ⟨z,hz⟩,map_add]
      map_smul':=by
        intro a u
        apply hardyEval_injective
        intro z hz
        rw [RingHom.id_apply,hardyEval_smul a (hardyRowVec F hF B hB hbound u) ⟨z,hz⟩,
          hardyRowVec_eval F hF B hB hbound (a • u) ⟨z,hz⟩,hardyRowVec_eval F hF B hB hbound u ⟨z,hz⟩,
          hardyEval_smul a u ⟨z,hz⟩,map_smul] }).mkContinuous B (hardyRowVec_norm F hF B hB hbound)
lemma actualHardyRowMultiplier_norm : ‖actualHardyRowMultiplier F hF B hB hbound‖≤B :=
  ContinuousLinearMap.opNorm_le_bound _ hB (hardyRowVec_norm F hF B hB hbound)
lemma actualHardyRowMultiplier_eval : IsHardyRowMultiplier F (actualHardyRowMultiplier F hF B hB hbound) :=
  hardyRowVec_eval F hF B hB hbound

end
end R427
