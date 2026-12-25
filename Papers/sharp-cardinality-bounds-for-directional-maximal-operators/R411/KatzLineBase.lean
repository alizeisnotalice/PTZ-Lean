import R411.MainFourIngredients
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def katzSlopeVec (t : ℝ) : DVec 1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _=>t)

@[simp] lemma katzSlopeVec_apply (t : ℝ) (i : Fin 1) : katzSlopeVec t i=t := rfl

lemma katzSlopeVec_eq (x : DVec 1) : katzSlopeVec (x 0)=x := by
  apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
  funext i
  have hi : i=0 := Subsingleton.elim _ _
  rw [hi]
  rfl

lemma katzSlopeNorm (x : DVec 1) : ‖x‖=|x 0| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_one,Real.norm_eq_abs]

lemma katzLineAverage_probability {n : ℕ} (v : DVec n) (r : ℝ) (f : DInput n) (x : DVec n) :
    actualLineAverage v r f x=∫⁻ t,‖f (x-t•v)‖ₑ ∂lineIntervalProbability r := by
  rw [lineIntervalProbability,lintegral_smul_measure,smul_eq_mul]
  rfl

lemma katzLineAverage_scale_pos {n : ℕ} (v : DVec n) {c r : ℝ} (hc : 0<c) (hr : 0<r)
    {f : DInput n} (hf : Measurable f) (x : DVec n) :
    actualLineAverage (c•v) r f x=actualLineAverage v (c*r) f x := by
  have HM (y : ℝ) : Measurable (fun t : ℝ=>y*t) := measurable_const.mul measurable_id
  have hF : Measurable (fun t : ℝ=>‖f (x-t•v)‖ₑ) := hf.enorm.comp (by fun_prop)
  rw [katzLineAverage_probability,katzLineAverage_probability,← lineIntervalProbability_scale hr,← lineIntervalProbability_scale (mul_pos hc hr)]
  rw [lintegral_map (show Measurable (fun t : ℝ=>‖f (x-t•(c•v))‖ₑ) from hf.enorm.comp (by fun_prop)) (HM r),lintegral_map hF (HM (c*r))]
  apply lintegral_congr
  intro t
  congr 2
  module

lemma katzLineAverage_neg {n : ℕ} (v : DVec n) (r : ℝ) {f : DInput n} (hf : Measurable f)
    (x : DVec n) : actualLineAverage (-v) r f x=actualLineAverage v r f x := by
  unfold actualLineAverage
  congr 1
  have hM : Measurable (fun t : ℝ=>‖f (x-t•v)‖ₑ) := hf.enorm.comp (by fun_prop)
  have hE : (Neg.neg : ℝ→ℝ) ⁻¹' Icc (-r) r=Icc (-r) r := by ext t; simp [mem_Icc]
  have HM := (Measure.measurePreserving_neg (volume:Measure ℝ)).restrict_preimage (measurableSet_Icc (a:=-r) (b:=r))
  rw [hE] at HM
  rw [← HM.lintegral_comp hM]
  simp [smul_neg,neg_smul]

lemma katzLineMax_scale_pos {n : ℕ} (v : DVec n) {c : ℝ} (hc : 0<c) {f : DInput n}
    (hf : Measurable f) (x : DVec n) : actualLineMax (c•v) f x=actualLineMax v f x := by
  apply le_antisymm
  · apply iSup_le
    intro r
    rw [katzLineAverage_scale_pos v hc r.property hf]
    exact le_iSup (fun r : {r : ℝ//0<r}=>actualLineAverage v r.val f x) ⟨c*r.val,mul_pos hc r.property⟩
  · apply iSup_le
    intro r
    have H := le_iSup (fun r : {r : ℝ//0<r}=>actualLineAverage (c•v) r.val f x) ⟨r.val/c,div_pos r.property hc⟩
    rw [katzLineAverage_scale_pos v hc (div_pos r.property hc) hf,show c*(r.val/c)=r.val by field_simp [hc.ne']] at H
    exact H

lemma katzLineMax_neg {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f)
    (x : DVec n) : actualLineMax (-v) f x=actualLineMax v f x := by
  unfold actualLineMax
  simp_rw [katzLineAverage_neg v _ hf x]

lemma katzLineMax_scale {n : ℕ} (v : DVec n) {c : ℝ} (hc : c≠0) {f : DInput n}
    (hf : Measurable f) (x : DVec n) : actualLineMax (c•v) f x=actualLineMax v f x := by
  rcases lt_or_gt_of_ne hc with h|h
  · rw [show c•v=(-c)•(-v) by simp, katzLineMax_scale_pos _ (neg_pos.mpr h) hf,katzLineMax_neg v hf]
  · exact katzLineMax_scale_pos v h hf x

theorem katzLineBound_one (M : ℝ) : ActualPositiveLineBound 1 M 9 := by
  intro Q instQ hc v hv u
  let w := katzSlopeVec 1
  have H (a : Q) : v a=v a 0•w := by
    apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    rw [hi]
    simp [w]
  have hne (a : Q) : v a 0≠0 := by
    intro h
    exact hv a (by rw [H a,h,zero_smul])
  have hU : actualOutputLp 2 (actualLabelLineMax v u)≤actualOutputLp 2 (actualLineMax w u) := by
    apply actualOutputLp_two_mono
    intro x
    apply iSup_le
    intro a
    rw [H a,katzLineMax_scale w (hne a) (Lp.stronglyMeasurable u).measurable]
  refine hU.trans ?_
  have HH := actualLineMax_square_bound w (Lp.stronglyMeasurable u).measurable
  rw [← actualOutputLp_two_square,← actualL2_norm_sq_energy] at HH
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : 0<(2:ℝ)),ENNReal.rpow_ofNat,ENNReal.rpow_ofNat,mul_pow,← ENNReal.ofReal_pow (norm_nonneg _)]
  exact HH.trans (mul_le_mul_right' (by norm_num) _)

end
end R411
