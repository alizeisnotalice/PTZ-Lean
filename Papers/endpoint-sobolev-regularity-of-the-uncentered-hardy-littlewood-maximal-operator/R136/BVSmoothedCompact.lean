import R136.BVLocalApproximation
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma mollification_eq_cutoff {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c x:BVSpace d) (n:ℕ) {r s:ℝ} (hx:x∈closedBall c r) (hs:r+(shrinkingBump d n).rOut< s):
    mollification u n x=mollification ((ball c s).indicator u) n x :=by
  simp only [mollification,convolution_def]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change u y*(shrinkingBump d n).normed volume (x-y)=(ball c s).indicator u y*(shrinkingBump d n).normed volume (x-y)
  by_cases hy:y∈ball c s
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    have hz:(shrinkingBump d n).normed volume (x-y)=0:=by
      by_contra h
      have H:x-y∈Function.support ((shrinkingBump d n).normed volume):=h
      rw [(shrinkingBump d n).support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm,dist_comm] at H
      apply hy
      exact (dist_triangle y x c).trans_lt (by linarith [show dist x c ≤ r from hx])
    simp [hz]

lemma normalized_bump_bounds (d n:ℕ):∃ K L:ℝ,0 ≤ K ∧ 0 ≤ L ∧
    (∀ y:BVSpace d,‖(shrinkingBump d n).normed volume y‖ ≤ K) ∧
    (∀ x y:BVSpace d,‖(shrinkingBump d n).normed volume x-(shrinkingBump d n).normed volume y‖ ≤ L*dist x y):=by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hc:ContDiff ℝ 1 k:=φ.contDiff_normed (μ:=volume)
  have hK:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  obtain ⟨K,hk⟩:=hK.exists_bound_of_continuous hc.continuous
  obtain ⟨L,hl⟩:=(hK.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by norm_num))
  let L':ℝ≥0:=⟨max L 0,le_max_right _ _⟩
  have hLip:LipschitzWith L' k:=by
    apply lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable (by norm_num))
    intro x
    exact_mod_cast (hl x).trans (le_max_left _ _)
  refine ⟨max K 0,L',le_max_right _ _,L'.coe_nonneg,fun y=>(hk y).trans (le_max_left _ _),?_⟩
  intro x y
  simpa [Real.dist_eq,Real.norm_eq_abs] using hLip.dist_le_mul x y

lemma integral_mollification_bound {d:ℕ} {g:BVSpace d→ℝ} (hg:Integrable g volume)
    (n:ℕ) {K:ℝ} (hK:∀ y:BVSpace d,‖(shrinkingBump d n).normed volume y‖ ≤ K) (x:BVSpace d):
    ‖mollification g n x‖ ≤ K*(∫ y,‖g y‖) :=by
  let k:BVSpace d→ℝ:=(shrinkingBump d n).normed volume
  simp only [mollification,convolution_def]
  change ‖∫ y,g y*k (x-y)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hg.norm.const_mul K)
  apply Eventually.of_forall
  intro y
  change ‖g y*k (x-y)‖ ≤ K*‖g y‖
  rw [norm_mul,mul_comm K]
  exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)

lemma integral_mollification_lip {d:ℕ} {g:BVSpace d→ℝ} (hg:Integrable g volume)
    (n:ℕ) {L:ℝ} (hL:∀ x y:BVSpace d,‖(shrinkingBump d n).normed volume x-(shrinkingBump d n).normed volume y‖ ≤ L*dist x y) (x z:BVSpace d):
    ‖mollification g n x-mollification g n z‖ ≤ L*(∫ y,‖g y‖)*dist x z :=by
  let φ:=shrinkingBump d n
  let k:BVSpace d→ℝ:=φ.normed volume
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hI(w:BVSpace d):Integrable (fun y=>g y*k (w-y)) volume:=hkS.convolutionExists_right (lsmul ℝ ℝ) hg.locallyIntegrable hkC w
  simp only [mollification,convolution_def]
  change ‖(∫ y,g y*k (x-y))-(∫ y,g y*k (z-y))‖ ≤ _
  rw [←integral_sub (hI x) (hI z)]
  simp_rw [←mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [mul_comm L, mul_assoc,←integral_mul_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hg.norm.mul_const _)
  apply Eventually.of_forall
  intro y
  change ‖g y*(k (x-y)-k (z-y))‖ ≤ ‖g y‖*(L*dist x z)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (hL (x-y) (z-y)).trans_eq (by rw [dist_sub_right])

/-- Uniform value and Lipschitz bounds on an inner closed ball at a fixed
positive smoothing radius, from an outer L¹ bound only. -/
theorem local_mollification_uniform_bounds {d:ℕ} (us:ℕ→BVSpace d→ℝ)
    (hu:∀ j,LocallyIntegrable (us j) volume) (c:BVSpace d) (n:ℕ) {r s M:ℝ}
    (hs:r+(shrinkingBump d n).rOut< s) (hM:0 ≤ M)
    (hBound:∀ j,(∫ y in ball c s,‖us j y‖) ≤ M):
    ∃ K L:ℝ,0 ≤ K ∧ 0 ≤ L ∧
      (∀ j x, x∈closedBall c r→‖mollification (us j) n x‖ ≤ K) ∧
      (∀ j x z,x∈closedBall c r→z∈closedBall c r→‖mollification (us j) n x-mollification (us j) n z‖ ≤ L*dist x z):=by
  obtain ⟨K,L,hK,hL,hKB,hLB⟩:=normalized_bump_bounds d n
  have hI(j:ℕ):Integrable ((ball c s).indicator (us j)) volume:=
    (integrable_indicator_iff measurableSet_ball).mpr (localIntegrable_ball (hu j) c s)
  have hN(j:ℕ):(∫ y,‖((ball c s).indicator (us j)) y‖) ≤ M:=by
    rw [show (fun y=>‖((ball c s).indicator (us j)) y‖)=(ball c s).indicator (fun y=>‖us j y‖) by
      funext y;by_cases hy:y∈ball c s <;> simp [hy],integral_indicator measurableSet_ball]
    exact hBound j
  refine ⟨K*M,L*M,mul_nonneg hK hM,mul_nonneg hL hM,?_,?_⟩
  · intro j x hx
    rw [mollification_eq_cutoff (hu j) c x n hx hs]
    exact (integral_mollification_bound (hI j) n hKB x).trans (mul_le_mul_of_nonneg_left (hN j) hK)
  · intro j x z hx hz
    rw [mollification_eq_cutoff (hu j) c x n hx hs,mollification_eq_cutoff (hu j) c z n hz hs]
    exact (integral_mollification_lip (hI j) n hLB x z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN j) hL) (dist_nonneg))

end
end R136
