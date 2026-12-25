import R136.BVLevelModels
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma clippedPos_nonneg (x:ℝ):0 ≤ min 1 (max 0 x):=le_min (by norm_num) (le_max_left _ _)
lemma clippedPos_le_one (x:ℝ):min 1 (max 0 x)≤1:=min_le_left _ _
lemma clippedPos_le_abs_sub {w v t:ℝ} (hv:v≤t):min 1 (max 0 (w-t))≤|w-v|:=by
  apply (min_le_right _ _).trans
  exact max_le (abs_nonneg _) (by linarith [le_abs_self (w-v)])

theorem level_limit_compatibility {d:ℕ} {D:Set (BVSpace d)} (hDf:volume D<⊤)
    {v:ℕ→BVSpace d→ℝ} {w m:BVSpace d→ℝ} (hw:IntegrableOn w D volume)
    (hv:∀ j,IntegrableOn (v j) D volume) (hm:IntegrableOn m D volume)
    (hm01:∀ y,m y=0∨m y=1)
    (hV:Tendsto (fun j=>∫ y in D,‖v j y-w y‖) atTop (𝓝 0))
    (t:ℝ) (hT:Tendsto (fun j=>∫ y in D,‖superlevelIndicator (v j) t y-m y‖) atTop (𝓝 0))
    (hI:∀j,IntegrableOn (superlevelIndicator (v j) t) D volume):
    ∀ᵐ y ∂volume.restrict D,(m y=0→w y≤t) ∧ (m y=1→t≤w y):=by
  let μ:=volume.restrict D
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact hDf⟩
  let A:=fun y=>min 1 (max 0 (w y-t))*(1-m y)
  let B:=fun y=>min 1 (max 0 (t-w y))*m y
  have hA0(y:BVSpace d):0≤A y:=mul_nonneg (clippedPos_nonneg _) (by rcases hm01 y with h|h <;> simp [h])
  have hB0(y:BVSpace d):0≤B y:=mul_nonneg (clippedPos_nonneg _) (by rcases hm01 y with h|h <;> simp [h])
  have hA1(y:BVSpace d):A y≤1:=by
    unfold A
    rcases hm01 y with h|h
    · simpa [h] using clippedPos_le_one (w y-t)
    · simp [h]
  have hB1(y:BVSpace d):B y≤1:=by
    unfold B
    rcases hm01 y with h|h
    · simp [h]
    · simpa [h] using clippedPos_le_one (t-w y)
  have hAi:Integrable A μ:=by
    refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hA0 y)];exact hA1 y)
    unfold A
    apply AEStronglyMeasurable.mul
    · exact (aemeasurable_const.min (aemeasurable_const.max (hw.aestronglyMeasurable.aemeasurable.sub aemeasurable_const))).aestronglyMeasurable
    · exact aestronglyMeasurable_const.sub hm.aestronglyMeasurable
  have hBi:Integrable B μ:=by
    refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hB0 y)];exact hB1 y)
    unfold B
    exact ((aemeasurable_const.min (aemeasurable_const.max (aemeasurable_const.sub hw.aestronglyMeasurable.aemeasurable))).aestronglyMeasurable).mul hm.aestronglyMeasurable
  have hPtA (j:ℕ) (y:BVSpace d):A y≤‖v j y-w y‖+‖superlevelIndicator (v j) t y-m y‖:=by
    rcases hm01 y with h|h
    · unfold A
      rw [h,sub_zero,mul_one]
      by_cases hy:t<v j y
      · have h':superlevelIndicator (v j) t y=1:=if_pos hy
        rw [h',sub_zero,norm_one]
        linarith [clippedPos_le_one (w y-t),norm_nonneg (v j y-w y)]
      · rw [Real.norm_eq_abs,abs_sub_comm (v j y)]
        exact (clippedPos_le_abs_sub (le_of_not_gt hy)).trans (le_add_of_nonneg_right (norm_nonneg _))
    · unfold A;rw [h,_root_.sub_self,mul_zero];positivity
  have hPtB (j:ℕ) (y:BVSpace d):B y≤‖v j y-w y‖+‖superlevelIndicator (v j) t y-m y‖:=by
    rcases hm01 y with h|h
    · unfold B;rw [h,mul_zero];positivity
    · unfold B;rw [h,mul_one]
      by_cases hy:t<v j y
      · rw [Real.norm_eq_abs]
        apply (min_le_right _ _).trans
        exact (max_le (abs_nonneg _) (by linarith [le_abs_self (v j y-w y)])).trans (le_add_of_nonneg_right (norm_nonneg _))
      · have h':superlevelIndicator (v j) t y=0:=if_neg hy
        rw [h',_root_.zero_sub,norm_neg,norm_one]
        linarith [clippedPos_le_one (t-w y),norm_nonneg (v j y-w y)]
  have hBoundA(j:ℕ):(∫ y,A y ∂μ)≤(∫ y,‖v j y-w y‖ ∂μ)+∫ y,‖superlevelIndicator (v j) t y-m y‖ ∂μ:=by
    change _≤(∫ y,‖(v j-w) y‖ ∂(volume.restrict D))+∫ y,‖(superlevelIndicator (v j) t-m) y‖ ∂(volume.restrict D)
    rw [←integral_add ((hv j).sub hw).norm ((hI j).sub hm).norm]
    exact integral_mono hAi (((hv j).sub hw).norm.add ((hI j).sub hm).norm) (hPtA j)
  have hBoundB(j:ℕ):(∫ y,B y ∂μ)≤(∫ y,‖v j y-w y‖ ∂μ)+∫ y,‖superlevelIndicator (v j) t y-m y‖ ∂μ:=by
    change _≤(∫ y,‖(v j-w) y‖ ∂(volume.restrict D))+∫ y,‖(superlevelIndicator (v j) t-m) y‖ ∂(volume.restrict D)
    rw [←integral_add ((hv j).sub hw).norm ((hI j).sub hm).norm]
    exact integral_mono hBi (((hv j).sub hw).norm.add ((hI j).sub hm).norm) (hPtB j)
  have HT:Tendsto (fun j=>(∫ y,‖v j y-w y‖ ∂μ)+∫ y,‖superlevelIndicator (v j) t y-m y‖ ∂μ) atTop (𝓝 0):=by simpa using hV.add hT
  have hAz:(∫ y,A y ∂μ)=0:=le_antisymm (ge_of_tendsto' HT hBoundA) (integral_nonneg hA0)
  have hBz:(∫ y,B y ∂μ)=0:=le_antisymm (ge_of_tendsto' HT hBoundB) (integral_nonneg hB0)
  have hAz':A=ᵐ[μ](fun _=>0):=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hA0) hAi).mp hAz
  have hBz':B=ᵐ[μ](fun _=>0):=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hB0) hBi).mp hBz
  filter_upwards [hAz',hBz'] with y hy hz
  constructor <;> intro h
  · change A y=0 at hy
    unfold A at hy;rw [h,sub_zero,mul_one] at hy
    exact sub_nonpos.mp (le_of_not_gt (fun hn=> (lt_min (by norm_num) (hn.trans_le (le_max_right _ _))).ne' hy))
  · change B y=0 at hz
    unfold B at hz;rw [h,mul_one] at hz
    exact sub_nonpos.mp (le_of_not_gt (fun hn=> (lt_min (by norm_num) (hn.trans_le (le_max_right _ _))).ne' hz))

end
end R136
