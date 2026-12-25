import R411.ThinBoxes
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 500000

def thinAmp (b : ℕ) : ℝ := (2*(1/(2*((b:ℝ)+1)))^b)/unitBallVol (1+b)
lemma thinAmp_pos (b : ℕ) : 0<thinAmp b := by unfold thinAmp; exact div_pos (by positivity) (unitBallVol_pos _)

lemma thinRadial_scaled_dist {a : ℕ} {s δ : ℝ} {x v : DVec a} {t : ℝ}
    (hs : 0<s) (hd : 0<δ) (hx0 : 0<‖x‖) (hx1 : ‖x‖≤s/2) (hv : ‖v‖=1)
    (hnear : ‖v-‖x‖⁻¹•x‖≤δ) (ht : |t-‖x‖|≤δ*s) :
    ‖x-t•v‖≤(3/2)*δ*s := by
  have h1 : x-t•v=(x-‖x‖•v)+(‖x‖-t)•v := by rw [sub_smul]; abel
  have h2 : x-‖x‖•v=(-‖x‖)•(v-‖x‖⁻¹•x) := by
    rw [smul_sub,neg_smul,smul_smul,neg_mul,mul_inv_cancel₀ hx0.ne',neg_smul,one_smul]
    abel
  rw [h1,h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,abs_of_nonneg (norm_nonneg _),abs_sub_comm]
  have Hb := mul_le_mul_of_nonneg_left hnear (norm_nonneg x)
  have Hx := mul_le_mul_of_nonneg_right hx1 hd.le
  linarith

lemma actualThinBox_hit {a b : ℕ} (ha : 0<a) {s δ : ℝ} (hs : 0<s) (hd : 0<δ)
    {x : DVec (a+b)} (hx : x∈thinOutputBox a b ha s)
    {v : DVec a} (hv : ‖v‖=1)
    (hnear : ‖v-‖eucPre x‖⁻¹•(-eucPre x)‖≤δ)
    {y : DVec (1+b)} (hy : y∈thinFiberBox b ‖eucPre x‖ δ s) :
    x+eucLineFrame (b:=b) v hv y ∈ thinInputBox a b δ s := by
  obtain ⟨hx0,hx1⟩ := thinOutput_norm ha hs hx
  have hp : 0<‖eucPre x‖ := by linarith
  obtain ⟨hy1,hy2⟩ := splitBox_mem.mp hy
  obtain ⟨hxA,hxB⟩ := splitBox_mem.mp hx
  let t := y (Fin.castAdd b ⟨0,by omega⟩)
  have ht : |t-‖eucPre x‖|≤δ*s := by
    have H := hy1 ⟨0,by omega⟩
    change t∈Icc (‖eucPre x‖-δ*s) (‖eucPre x‖+δ*s) at H
    exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
  have H := thinRadial_scaled_dist hs hd (x:= -eucPre x) (v:=v)
    (by simpa using hp) (by simpa using hx1) hv
    (by simpa only [norm_neg] using hnear) (t:=t) (by simpa only [norm_neg] using ht)
  have H' : ‖eucPre x+t•v‖≤3*δ*s := by
    rw [show -eucPre x-t•v=-(eucPre x+t•v) by abel,norm_neg] at H
    linarith [mul_pos hd hs]
  apply splitBox_mem.mpr
  constructor
  · intro i
    have HC : |(eucPre x+t•v) i|≤3*δ*s := (euc_coord_abs_le_norm _ i).trans H'
    have Hcc : eucPre (x+eucLineFrame (b:=b) v hv y) i=(eucPre x+t•v) i := by
      simp [eucLineFrameFun,t]
    rw [Hcc]
    exact abs_le.mp HC
  · intro i
    have Hcc : eucPost (x+eucLineFrame (b:=b) v hv y) i=eucPost x i+eucPost y i := by
      simp [eucLineFrameFun]
    rw [Hcc]
    have hb : s/(4*((b:ℝ)+1))≤s := (div_le_iff₀ (by positivity)).mpr (by
      have H : 0≤(b:ℝ)*s := by positivity
      nlinarith)
    exact ⟨by linarith [(hxB i).1,(hy2 i).1,hb],by linarith [(hxB i).2,(hy2 i).2,hb]⟩

lemma thinFiber_mass_ratio (b : ℕ) (t0 δ s : ℝ) (hd : 0<δ) (hs : 0<s) :
    ENNReal.ofReal (thinAmp b*δ)*volume (ball (0:DVec (1+b)) s) =
      volume (thinFiberBox b t0 δ s) := by
  rw [thinFiberBox_volume,actualThin_volume_normalizer hs]
  have HV : volume (ball (0:DVec (1+b)) 1)=ENNReal.ofReal (unitBallVol (1+b)) :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  rw [HV,← ENNReal.ofReal_pow (by positivity : 0≤s/(2*((b:ℝ)+1))),
    ← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤2*δ*s),
    ← ENNReal.ofReal_mul (by positivity : 0≤s^(1+b)),
    ← ENNReal.ofReal_mul (mul_nonneg (thinAmp_pos b).le hd.le)]
  congr 1
  unfold thinAmp
  rw [pow_add,pow_one,div_pow,one_pow,div_pow]
  field_simp [ne_of_gt (unitBallVol_pos (1+b)),show (2*((b:ℝ)+1))≠0 by positivity]
  ring

/-- Genuine one-plane lower at the prescribed positive radius s, not an
all-scale or unreconciled coordinate proxy. -/
theorem actualThinBox_pointwise {a b : ℕ} (ha : 0<a) {s δ : ℝ} (hs : 0<s) (hd : 0<δ) (hd1 : δ≤1/32)
    {x : DVec (a+b)} (hx : x∈thinOutputBox a b ha s)
    {v : DVec a} (hv : ‖v‖=1) (hnear : ‖v-‖eucPre x‖⁻¹•(-eucPre x)‖≤δ) :
    ENNReal.ofReal (thinAmp b*δ)≤actualThinAverage (actualLinePlusPlane (b:=b) v hv) s (thinBoxTest a b δ s) x := by
  have hf : Measurable (thinBoxTest a b δ s) := measurable_const.indicator (eucBox_measurable _ _)
  rw [actualThinAverage_eq_isometric_frame (actualLinePlusPlane v hv) (eucLineFrame v hv) rfl s hf x]
  let B := thinFiberBox b ‖eucPre x‖ δ s
  obtain ⟨hx0,hx1⟩ := thinOutput_norm ha hs hx
  have hsub : B⊆ball (0:DVec (1+b)) s := thinFiber_inside_ball hd hd1 hs hx0 hx1
  have H : volume B≤∫⁻ y in ball (0:DVec (1+b)) s, ‖thinBoxTest a b δ s (x+eucLineFrame v hv y)‖ₑ := by
    calc
      _ = ∫⁻ y in B, (1:ℝ≥0∞) := by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
      _ = ∫⁻ y in B, ‖thinBoxTest a b δ s (x+eucLineFrame v hv y)‖ₑ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (eucBox_measurable _ _ : MeasurableSet B)] with y hy
        rw [thinBoxTest,indicator_of_mem (actualThinBox_hit ha hs hd hx hv hnear hy),enorm_one]
      _ ≤ _ := lintegral_mono_set hsub
  rw [← thinFiber_mass_ratio b ‖eucPre x‖ δ s hd hs] at H
  rw [mul_comm (volume (ball (0:DVec (1+b)) s))⁻¹,← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (Metric.measure_ball_pos volume (0:DVec (1+b)) hs).ne')
    (Or.inl measure_ball_lt_top.ne)).mpr H

end
end R411
