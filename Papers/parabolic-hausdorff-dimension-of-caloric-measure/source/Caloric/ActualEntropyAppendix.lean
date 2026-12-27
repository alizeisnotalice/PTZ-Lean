import Caloric.ActualEntropyAllPanels

/-! Literal Appendix certificate: all 10,368 source panels in the
square-root age variable, with the exact same endpoints. Every block
is kernel-reduced rational arithmetic and the analytic panel receiver
transports those inequalities to the true integrals. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Finset MeasureTheory

lemma entropy_realKnot_zero : realKnot 0=pairWidth^2 := by
  have h : certKnot 0=1/2^18 := by decide +kernel
  unfold realKnot
  rw [h]
  norm_num [pairWidth]

lemma entropy_realKnot_end : realKnot 10368=25 := by
  have h : certKnot 10368=5 := by decide +kernel
  unfold realKnot
  rw [h]
  norm_num

theorem actual_entropy_appendix_proxy :
    (∫ r in pairWidth^2..25,pairProxy r)≤(-2183138/10000000:ℝ) := by
  obtain ⟨h0,h1,hE,hD⟩ := entropy_all_panels
  rw [entropy_realKnot_zero,entropy_realKnot_end] at hE
  exact hE.trans (by norm_num)

theorem actual_entropy_appendix_jitter :
    pairJitterCoeff*(∫ r in pairWidth^2..25,pairDrift r)≤(120801/10000000:ℝ) := by
  obtain ⟨h0,h1,hE,hD⟩ := entropy_all_panels
  rw [entropy_realKnot_zero,entropy_realKnot_end] at hD
  have hS := (certSqrt_encloses 26 (by norm_num)).1
  have hp : (0:ℝ)<certSqrtLo 26 := by
    have h : (0:ℚ)<certSqrtLo 26 := by decide +kernel
    exact_mod_cast h
  have hPi : (0:ℝ)<certPiLo := by exact_mod_cast certPiLo_pos
  let KQ : ℚ := 17/(12*certPiLo*26^2*certSqrtLo 26)
  have hK0 : 0≤pairJitterCoeff := by unfold pairJitterCoeff pairSpacing;positivity
  have hK : pairJitterCoeff≤KQ := by
    unfold pairJitterCoeff pairSpacing KQ
    push_cast
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left certPiLo_le (by norm_num)) (by norm_num))
      hS (by linarith : (0:ℝ)≤certSqrtLo 26) (by positivity)
  have hn : (0:ℝ)≤(92338588842743/1000000000000:ℚ) := by norm_num
  have hMul : pairJitterCoeff*(∫ r in pairWidth^2..25,pairDrift r)≤
      (KQ:ℝ)*(92338588842743/1000000000000:ℚ) := by
    exact (mul_le_mul_of_nonneg_left hD hK0).trans (mul_le_mul_of_nonneg_right hK hn)
  apply hMul.trans
  have hQ : KQ*(92338588842743/1000000000000:ℚ)≤120801/10000000 := by
    unfold KQ
    decide +kernel
  have hQR : (((KQ*(92338588842743/1000000000000:ℚ)):ℚ):ℝ)≤((120801/10000000:ℚ):ℝ):=Rat.cast_le.mpr hQ
  push_cast at hQR ⊢
  exact hQR

end Caloric.Actual
