import Caloric.ActualEntropyProxy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact convex entropy proxy with the renewal-jitter error, in the
original argument. This is pointwise mathematical control; the real
random release weights and their expectation must separately produce
the hypotheses j≤J≤U and L−Z≤J. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory

theorem pairPsi_hasDerivAt {u:ℝ} (hu:0<u) :
    HasDerivAt pairPsi (2+log (u*(1+u))) u := by
  have hU : 0<1+u := by linarith
  have h1 := ((hasDerivAt_id u).const_add 1).mul
    (Real.hasDerivAt_log hU.ne' |>.comp u ((hasDerivAt_id u).const_add 1))
  have h2 := (hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')
  have h := h1.add h2
  unfold pairPsi
  convert h using 1
  · rfl
  · simp only [Function.comp_apply,id_eq,mul_one,one_mul]
    rw [Real.log_mul hu.ne' hU.ne']
    field_simp [hu.ne',hU.ne'] <;> ring

theorem actual_proxy_pointwise_jitter (he:pairEta<1) {r J Z:ℝ} (hr:0<r)
    (hJ:exteriorJ r≤J) (hU:J≤pairHi r) (hL:pairLo r-Z≤J) (hZ:0≤Z) :
    pairPsi J≤pairProxy r+pairDrift r*Z := by
  have hj := exteriorJ_pos hr
  have hJ0 := hj.trans_le hJ
  have hLo := pairLo_pos hr
  have hHi := hLo.trans_le (pairLo_le_hi he hr)
  have hB0 : 0≤pairDrift r := le_max_left _ _
  by_cases hIn:pairLo r≤J
  · have h := pairPsi_convex.le_max_of_mem_Icc hLo.le hHi.le ⟨hIn,hU⟩
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hB0 hZ))
  · have hJLo : J<pairLo r := lt_of_not_ge hIn
    let F (u:ℝ) := pairPsi u+pairDrift r*u
    have hF (u:ℝ) (hu:0<u) : HasDerivAt F (2+log (u*(1+u))+pairDrift r) u := by
      convert (pairPsi_hasDerivAt hu).add ((hasDerivAt_id u).const_mul (pairDrift r)) using 1
      · rfl
      · simp
    have hMono : MonotoneOn F (Icc J (pairLo r)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro u hu
        exact (hF u (hJ0.trans_le hu.1)).continuousAt.continuousWithinAt
      · intro u hu
        exact (hF u (hJ0.trans_le (interior_subset hu).1)).differentiableAt.differentiableWithinAt
      · intro u hu
        have h0 : J≤u := (interior_subset hu).1
        have hu0 := hJ0.trans_le h0
        rw [(hF u hu0).deriv]
        have hp : exteriorJ r*(1+exteriorJ r)≤u*(1+u) :=
          mul_le_mul (hJ.trans h0) (by linarith [hJ,h0]) (by positivity) hu0.le
        have hl := Real.log_le_log (by positivity) hp
        have hb : -2-log (exteriorJ r*(1+exteriorJ r))≤pairDrift r := le_max_right _ _
        linarith
    have hDiff := hMono ⟨le_rfl,hJLo.le⟩ ⟨hJLo.le,le_rfl⟩ hJLo.le
    have hE : pairPsi J≤pairPsi (pairLo r)+pairDrift r*(pairLo r-J) := by
      unfold F at hDiff
      linarith
    have hMul := mul_le_mul_of_nonneg_left (show pairLo r-J≤Z by linarith) hB0
    exact hE.trans (add_le_add (le_max_left _ _) hMul)

end Caloric.Actual
