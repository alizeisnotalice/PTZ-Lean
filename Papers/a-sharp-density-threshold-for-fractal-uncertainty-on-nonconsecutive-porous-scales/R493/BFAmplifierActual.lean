import R493.BFAmplifierStatement
import R493.BFProfile
import R493.BFChebFrequency
namespace R493
open MeasureTheory Set Filter Metric
open scoped FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Complete actual Chebyshev multiplier: real pointwise mass amplification,
uniform global bound and the precise L² Fourier support enlargement,
with no finite-measure-symbol assumption. -/
theorem actual_BFAmplifier (d:ℕ) (hd:1≤d) :
    ∃ cA:ℝ,0<cA ∧ BFAmplifier d cA := by
  obtain ⟨α,hα,v,q,hband,hv,hq,hlo,hu⟩ := BFprofile d hd
  refine ⟨Real.sqrt α/4,by positivity,?_⟩
  intro y e r δ n hr hδ hδ' hn
  let z := capCenter y e r
  let b := (1/2+2*δ)*r
  let b' := (1/2+δ)*r
  have hb : 0<b := by dsimp[b]; positivity
  have hb' : 0<b' := by dsimp[b']; positivity
  have hbb' : b'<b := by dsimp[b,b']; nlinarith [mul_pos hδ hr]
  have hbr : b≤r := by dsimp[b]; nlinarith [mul_pos (show 0<1/2-2*δ by linarith) hr]
  let V := translateSchwartz z (BFdilate b⁻¹ (inv_pos.mpr hb) v)
  let u := fun x:DVec d => b⁻¹ • (x-z)
  have hu' (x:DVec d) : ‖u x‖=‖x-z‖/b := by
    dsimp[u]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),←div_eq_inv_mul]
  have hV (x:DVec d) : V x=(((1-‖u x‖^2)*q (u x):ℝ):ℂ) := by
    dsimp only [V]
    rw [translateSchwartz_apply,BFdilate_apply,hv]
  have hreal (x:DVec d) : V x=((V x).re:ℂ) := by rw [hV]; simp only [Complex.ofReal_re]
  have hVre (x:DVec d) : (V x).re=(1-‖u x‖^2)*q (u x) := by rw [hV]; simp only [Complex.ofReal_re]
  have hbd0 (x:DVec d) : 0≤1+(V x).re := by
    rw [hVre]
    have H := mul_le_mul_of_nonneg_right
      (show -(1+‖u x‖^2)≤1-‖u x‖^2 by linarith) (hq (u x))
    nlinarith only [hu (u x),H]
  have hbd2 (x:DVec d) : 1+(V x).re≤2 := by
    rw [hVre]
    have H := mul_le_mul_of_nonneg_right
      (show 1-‖u x‖^2≤1+‖u x‖^2 by nlinarith [sq_nonneg ‖u x‖]) (hq (u x))
    linarith [hu (u x),H]
  have hbandV : BFBand b⁻¹ V := by
    have H := BFband_translate _ (BFband_dilate v hband b⁻¹ (inv_pos.mpr hb)) z
    simpa [V] using H
  let w := BFmultiplier V hbd0 hbd2 n
  refine ⟨w,?_,?_,?_,?_⟩
  · intro x hx
    change x∉Metric.ball z b at hx
    rw [Metric.mem_ball,dist_eq_norm] at hx
    have hnorm : 1≤‖u x‖ := by rw [hu']; exact (le_div_iff₀ hb).mpr (by linarith [le_of_not_gt hx])
    have hnon : (V x).re≤0 := by
      rw [hVre]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (‖u x‖-1)]) (hq (u x))
    change ‖(BFcheb n (1+(V x).re):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact BFcheb_unit n (by linarith [hbd0 x]) (by linarith)
  · intro x hx
    change x∈Metric.ball z b' at hx
    rw [Metric.mem_ball,dist_eq_norm] at hx
    have hU : ‖u x‖*b < b' := by rw [hu',div_mul_cancel₀ _ hb.ne']; exact hx
    have hu1 : ‖u x‖<1 := by
      apply (lt_of_mul_lt_mul_right _ hb.le)
      simpa using hU.trans hbb'
    have hh : δ<1-‖u x‖ := by
      have H := mul_le_mul_of_nonneg_left hbr (show 0≤1-‖u x‖ by linarith)
      have H' : δ*r < (1-‖u x‖)*r := by dsimp[b,b'] at *; nlinarith only [hU,H]
      exact lt_of_mul_lt_mul_right H' hr.le
    have hsq : δ≤1-‖u x‖^2 := by nlinarith [mul_nonneg (norm_nonneg (u x)) (show 0≤1-‖u x‖ by linarith)]
    have hgain : 1+α*δ≤1+(V x).re := by
      rw [hVre]
      have H := mul_le_mul hsq (hlo (u x) hu1.le) hα.le (by linarith : 0≤1-‖u x‖^2)
      linarith
    change Real.exp ((Real.sqrt α/4)*(n:ℝ)*Real.sqrt δ)/2≤‖(BFcheb n (1+(V x).re):ℂ)‖
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact BFcheb_exp_gain n hα hδ hgain (hbd2 x)
  · exact w.bd
  · intro S R f hR hf
    have H := BFmult_freq (inv_nonneg.mpr hb.le) V hbandV hreal hbd0 hbd2 S R f hf n
    simpa [w,b,div_eq_mul_inv] using H
end
end R493
