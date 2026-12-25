import R136.SoftTruncation
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1000000

def layerTent (s:ℝ):ℝ:=max 0 (1-|s-1|)
def layerRamp (s:ℝ):ℝ:=∫ t in (0:ℝ)..s,layerTent t
lemma layerTent_continuous:Continuous layerTent:=by unfold layerTent;fun_prop
lemma layerTent_nonneg (s:ℝ):0≤layerTent s:=le_max_left _ _
lemma layerTent_le_one (s:ℝ):layerTent s≤1:=max_le zero_le_one (by linarith [abs_nonneg (s-1)])
lemma layerTent_zero_left {s:ℝ} (h:s≤0):layerTent s=0:=by
  unfold layerTent
  rw [abs_of_nonpos (by linarith: s-1≤0),max_eq_left (by linarith)]
lemma layerTent_zero_right {s:ℝ} (h:2≤s):layerTent s=0:=by
  unfold layerTent
  rw [abs_of_nonneg (by linarith:0≤ s-1),max_eq_left (by linarith)]
lemma layerTent_left {s:ℝ} (h0:0≤s) (h1:s≤1):layerTent s=s:=by
  unfold layerTent
  rw [abs_of_nonpos (by linarith:s-1≤0)]
  rw [show (1:ℝ)-( -(s-1))=s by ring,max_eq_right h0]
lemma layerTent_right {s:ℝ} (h1:1≤s) (h2:s≤2):layerTent s=2-s:=by
  unfold layerTent
  rw [abs_of_nonneg (by linarith:0≤s-1)]
  rw [show (1:ℝ)-(s-1)=2-s by ring,max_eq_right (by linarith)]
lemma layerRamp_hasDerivAt (s:ℝ):HasDerivAt layerRamp (layerTent s) s:=
  intervalIntegral.integral_hasDerivAt_right ((layerTent_continuous.intervalIntegrable _ _))
    (layerTent_continuous.stronglyMeasurableAtFilter _ _) layerTent_continuous.continuousAt
lemma layerRamp_contDiff:ContDiff ℝ 1 layerRamp:=by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun s=>(layerRamp_hasDerivAt s).differentiableAt,by
    rw [show deriv layerRamp=layerTent from funext fun s=>(layerRamp_hasDerivAt s).deriv]
    exact layerTent_continuous⟩
lemma layerRamp_mono:Monotone layerRamp:=by
  apply monotone_of_deriv_nonneg
  · exact layerRamp_contDiff.differentiable (by norm_num)
  · intro s
    rw [(layerRamp_hasDerivAt s).deriv]
    exact layerTent_nonneg s
lemma layerRamp_zero_left {s:ℝ} (h:s≤0):layerRamp s=0:=by
  unfold layerRamp
  rw [show (∫ t in (0:ℝ)..s,layerTent t)=∫ _ in (0:ℝ)..s,0 from by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_ge h] at ht
    exact layerTent_zero_left ht.2,intervalIntegral.integral_zero]
lemma layerRamp_two:layerRamp 2=1:=by
  unfold layerRamp
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=1)
    (layerTent_continuous.intervalIntegrable 0 1) (layerTent_continuous.intervalIntegrable 1 2)]
  have h1:(∫ t in (0:ℝ)..1,layerTent t)=∫ t in (0:ℝ)..1,t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num: (0:ℝ)≤1)] at ht
    exact layerTent_left ht.1 ht.2
  have h2:(∫ t in (1:ℝ)..2,layerTent t)=∫ t in (1:ℝ)..2,2-t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num: (1:ℝ)≤2)] at ht
    exact layerTent_right ht.1 ht.2
  have h2':(∫ t in (1:ℝ)..2,2-t)=(∫ _t in (1:ℝ)..2,(2:ℝ))-(∫ t in (1:ℝ)..2,t):=
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable (1:ℝ) 2) (continuous_id.intervalIntegrable (1:ℝ) 2)
  rw [h1,h2,h2',integral_id,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  norm_num
lemma layerRamp_one_right {s:ℝ} (h:2≤s):layerRamp s=1:=by
  have H:(∫ t in (2:ℝ)..s,layerTent t)=0:=by
    rw [show (∫ t in (2:ℝ)..s,layerTent t)=∫ _ in (2:ℝ)..s,0 from by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le h] at ht
      exact layerTent_zero_right ht.1,intervalIntegral.integral_zero]
  have H':layerRamp s=layerRamp 2+∫ t in (2:ℝ)..s,layerTent t:=by
    unfold layerRamp
    exact (intervalIntegral.integral_add_adjacent_intervals (layerTent_continuous.intervalIntegrable 0 2)
      (layerTent_continuous.intervalIntegrable 2 s)).symm
  rw [H',layerRamp_two,H,add_zero]
lemma layerRamp_bounds (s:ℝ):0≤layerRamp s ∧ layerRamp s≤1:=by
  by_cases h:s≤0
  · rw [layerRamp_zero_left h];norm_num
  · by_cases h':2≤s
    · rw [layerRamp_one_right h'];norm_num
    · exact ⟨by simpa [layerRamp_zero_left (le_rfl: (0:ℝ)≤0)] using layerRamp_mono (le_of_not_ge h),
        by simpa [layerRamp_two] using layerRamp_mono (le_of_not_ge h')⟩

end
end R136
