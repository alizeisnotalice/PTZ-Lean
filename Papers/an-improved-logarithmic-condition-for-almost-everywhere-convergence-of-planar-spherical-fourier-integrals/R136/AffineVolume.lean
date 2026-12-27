import R136.StepGeometry
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

lemma affine_preimage_volume {d:ℕ} (x:X d) (r:ℝ) (hr:0<r) (S:Set (X d)):
    volume ((fun z:X d=>x+r•z) ⁻¹' S)=(ENNReal.ofReal (r^d))⁻¹*volume S := by
  have hD:Module.finrank ℝ (X d)=d:=by simp [X]
  have hE:ENNReal.ofReal |(r ^ Module.finrank ℝ (X d))⁻¹|=(ENNReal.ofReal (r^d))⁻¹:=by
    rw [hD,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le d)),ENNReal.ofReal_inv_of_pos (pow_pos hr d)]
  calc
    volume ((fun z:X d=>x+r•z) ⁻¹' S)=volume
      ((fun z:X d=>r•z) ⁻¹' ((fun z:X d=>x+z) ⁻¹' S)):=rfl
    _ = ENNReal.ofReal |(r ^ Module.finrank ℝ (X d))⁻¹| *
       volume ((fun z:X d=>x+z) ⁻¹' S) :=
       Measure.addHaar_preimage_smul volume hr.ne' _
    _ = _ := by rw [hE,measure_preimage_add]

end
end R136
