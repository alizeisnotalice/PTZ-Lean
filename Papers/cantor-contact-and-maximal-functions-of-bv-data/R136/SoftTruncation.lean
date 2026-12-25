import R136.BVApproximation
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 800000

def clipSlope (l δ t:ℝ):ℝ:=max 0 (min 1 ((l-δ-t)/δ))
def softMin (l δ t:ℝ):ℝ:=l-2*δ+∫ s in (l-2*δ)..t,clipSlope l δ s

lemma clipSlope_continuous (l δ:ℝ):Continuous (clipSlope l δ):=by
  unfold clipSlope
  fun_prop
lemma clipSlope_nonneg (l δ t:ℝ):0≤clipSlope l δ t:=le_max_left _ _
lemma clipSlope_le_one (l δ t:ℝ):clipSlope l δ t≤1:=max_le (by norm_num) (min_le_left _ _)
lemma clipSlope_below {l δ t:ℝ} (hδ:0<δ) (ht:t≤l-2*δ):
    clipSlope l δ t=1 := by
  unfold clipSlope
  rw [min_eq_left ((le_div_iff₀ hδ).mpr (by linarith)),max_eq_right (by norm_num)]
lemma clipSlope_above {l δ t:ℝ} (hδ:0<δ) (ht:l-δ≤t):
    clipSlope l δ t=0 := by
  unfold clipSlope
  have H:(l-δ-t)/δ≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [max_eq_left ((min_le_right _ _).trans H)]

lemma softMin_hasDerivAt (l δ t:ℝ):HasDerivAt (softMin l δ) (clipSlope l δ t) t := by
  unfold softMin
  have H:=intervalIntegral.integral_hasDerivAt_right (a:=l-2*δ) (b:=t)
    ((clipSlope_continuous l δ).intervalIntegrable _ _)
    ((clipSlope_continuous l δ).stronglyMeasurableAtFilter _ _) (clipSlope_continuous l δ).continuousAt
  exact H.const_add _

lemma softMin_contDiff (l δ:ℝ):ContDiff ℝ 1 (softMin l δ):=by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t=>(softMin_hasDerivAt l δ t).differentiableAt,by
    have h:(deriv (softMin l δ))=clipSlope l δ:=funext (fun t=>(softMin_hasDerivAt l δ t).deriv)
    rw [h]
    exact clipSlope_continuous l δ⟩

lemma softMin_deriv_bound (l δ t:ℝ):|deriv (softMin l δ) t|≤1 := by
  rw [(softMin_hasDerivAt l δ t).deriv,abs_of_nonneg (clipSlope_nonneg _ _ _)]
  exact clipSlope_le_one _ _ _

lemma softMin_deriv_zero {l δ t:ℝ} (hδ:0<δ) (ht:l-δ≤t):
    deriv (softMin l δ) t=0:= (softMin_hasDerivAt l δ t).deriv.trans (clipSlope_above hδ ht)

lemma softMin_lipschitz (l δ:ℝ):LipschitzWith 1 (softMin l δ):=by
  apply lipschitzWith_of_nnnorm_deriv_le (fun t=>(softMin_hasDerivAt l δ t).differentiableAt)
  intro t
  exact_mod_cast (softMin_deriv_bound l δ t)

lemma softMin_eq_below {l δ t:ℝ} (hδ:0<δ) (ht:t≤l-2*δ):
    softMin l δ t=t := by
  unfold softMin
  have hI:∫ s in (l-2*δ)..t,clipSlope l δ s=∫ _s in (l-2*δ)..t,1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_ge ht] at hs
    exact clipSlope_below hδ hs.2
  rw [hI,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  ring

lemma softMin_eq_above {l δ t:ℝ} (hδ:0<δ) (ht:l-δ≤t):
    softMin l δ t=softMin l δ (l-δ) := by
  unfold softMin
  have hI:∫ s in (l-δ)..t,clipSlope l δ s=0 := by
    have E:∫ s in (l-δ)..t,clipSlope l δ s=∫ _s in (l-δ)..t,0 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact clipSlope_above hδ hs.1
    rw [E,intervalIntegral.integral_zero]
  rw [←intervalIntegral.integral_add_adjacent_intervals
    ((clipSlope_continuous l δ).intervalIntegrable (l-2*δ) (l-δ))
    ((clipSlope_continuous l δ).intervalIntegrable (l-δ) t),hI,add_zero]

lemma softMin_middle_bounds {l δ t:ℝ} (hδ:0<δ) (ht1:l-2*δ≤t) (ht2:t≤l-δ):
    l-2*δ≤softMin l δ t ∧ softMin l δ t≤t := by
  unfold softMin
  have h1:0≤∫ s in (l-2*δ)..t,clipSlope l δ s:=
    intervalIntegral.integral_nonneg ht1 (fun _ _=>clipSlope_nonneg _ _ _)
  have h2:∫ s in (l-2*δ)..t,clipSlope l δ s≤∫ _s in (l-2*δ)..t,1:=by
    apply intervalIntegral.integral_mono_on ht1 ((clipSlope_continuous l δ).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro s hs
    exact clipSlope_le_one _ _ _
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h2
  exact ⟨by linarith,by linarith⟩

theorem softMin_uniform_error {l δ:ℝ} (hδ:0<δ) (t:ℝ):
    |softMin l δ t-min t l|≤2*δ := by
  by_cases h1:t≤l-2*δ
  · rw [softMin_eq_below hδ h1,min_eq_left (by linarith),sub_self,abs_zero]
    linarith
  · by_cases h2:t≤l-δ
    · obtain ⟨hl,hu⟩:=softMin_middle_bounds hδ (le_of_not_ge h1) h2
      rw [min_eq_left (by linarith),abs_le]
      constructor <;> linarith
    · rw [softMin_eq_above hδ (le_of_not_ge h2)]
      obtain ⟨hl,hu⟩:=softMin_middle_bounds hδ (by linarith: l-2*δ≤l-δ) le_rfl
      rw [abs_le]
      constructor
      · have H:min t l≤l:=min_le_right _ _
        linarith
      · have H:l-δ ≤ min t l:=le_min (by linarith) (by linarith)
        linarith

end
end R136
