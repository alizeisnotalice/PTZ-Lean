import R17.AffineNormalize

namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Exact affine Jacobian for the actual Euclidean Haar measure. -/
lemma affineMap_volume (c:X d) {s:ℝ} (hs:0<s):
    Measure.map (fun x:X d=>c+s • x) volume=
      ENNReal.ofReal ((s^d)⁻¹) • volume:=by
  have hm:Measurable (fun x:X d=>s • x):=measurable_const.smul measurable_id
  have ha:Measurable (fun x:X d=>c+x):=measurable_const.add measurable_id
  change Measure.map ((fun x:X d=>c+x) ∘ fun x:X d=>s • x) volume=_
  rw [←Measure.map_map ha hm,Measure.map_addHaar_smul volume hs.ne',
    finrank_euclideanSpace_fin,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _)),
    Measure.map_smul, (measurePreserving_add_left (volume:Measure (X d)) c).map_eq]

lemma affine_closedBall_preimage (c:X d) {s:ℝ} (hs:0<s) :
    (fun x:X d=>c+s • x) ⁻¹' closedBall c s=closedBall 0 1:=by
  ext x
  change c+s • x∈closedBall c s ↔ x∈closedBall 0 1
  rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_zero_right,
    add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]
  constructor
  · intro H;exact (mul_le_mul_left hs).mp (by simpa only [mul_one] using H)
  · intro H;simpa only [mul_one] using mul_le_mul_of_nonneg_left H hs.le

/-- True restricted affine substitution, normalized exactly by s^d. -/
theorem affineLIntegral_closedBall (c:X d) {s:ℝ} (hs:0<s)
    {F:X d→ℝ≥0∞} (hm:Measurable F):
    (∫⁻x in closedBall c s,F x ∂volume)=ENNReal.ofReal (s^d)*
      ∫⁻x in closedBall (0:X d) 1,F (c+s • x) ∂volume:=by
  have H:=setLIntegral_map (μ:=(volume:Measure (X d))) (g:=fun x:X d=>c+s • x) (s:=closedBall c s)
    measurableSet_closedBall hm (measurable_const.add (measurable_const.smul measurable_id))
  rw [affineMap_volume c hs,Measure.restrict_smul,lintegral_smul_measure,
    affine_closedBall_preimage c hs] at H
  rw [←H,smul_eq_mul,←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg hs.le _),
    mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),ENNReal.ofReal_one,one_mul]

end
end R17
