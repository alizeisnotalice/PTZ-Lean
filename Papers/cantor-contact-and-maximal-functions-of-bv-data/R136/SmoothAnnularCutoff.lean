import R136.ActualBVSobolev
import Mathlib.Analysis.InnerProductSpace.Calculus
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def radialStepBump:ContDiffBump (0:ℝ):=⟨1/4,1,by norm_num,by norm_num⟩
def radialStep (t:ℝ):ℝ:=radialStepBump (max t 0)

lemma radialStep_range (t:ℝ):0≤radialStep t ∧ radialStep t≤1:=
  ⟨radialStepBump.nonneg,radialStepBump.le_one⟩
lemma radialStep_one {t:ℝ} (ht:t≤1/4):radialStep t=1:=by
  apply radialStepBump.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  change max t 0≤(1/4:ℝ)
  exact max_le ht (by norm_num)
lemma radialStep_zero {t:ℝ} (ht:1≤t):radialStep t=0:=by
  apply radialStepBump.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact ht.trans (le_max_left _ _)

lemma radialStep_smooth:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) radialStep:=by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht:0<t
  · apply (radialStepBump.contDiffAt (x:=t)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    unfold radialStep
    rw [max_eq_left hs.le]
  · apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    have h: t<(1/4:ℝ):=(le_of_not_gt ht).trans_lt (by norm_num)
    filter_upwards [Iio_mem_nhds h] with s hs
    exact radialStep_one hs.le

lemma max_zero_lipschitz:LipschitzWith 1 (fun t:ℝ=>max t 0):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  exact abs_max_sub_max_le_abs _ _ _

def radialStepC:ℝ≥0:=Classical.choose
  (ContDiff.lipschitzWith_of_hasCompactSupport radialStepBump.hasCompactSupport
    (radialStepBump.contDiff (n:=1)) (by norm_num))

lemma radialStep_lipschitz:LipschitzWith radialStepC radialStep:=by
  have h:LipschitzWith radialStepC radialStepBump:=Classical.choose_spec
    (ContDiff.lipschitzWith_of_hasCompactSupport radialStepBump.hasCompactSupport
      (radialStepBump.contDiff (n:=1)) (by norm_num))
  simpa only [mul_one] using h.comp max_zero_lipschitz

def annularCutoff {d:ℕ} (x:BVSpace d) (r h:ℝ) (y:BVSpace d):ℝ:=
  radialStep ((‖y-x‖^2-r^2)/((r+h)^2-r^2))

def annularCutoffC:ℝ:=2*(radialStepC:ℝ)+1
lemma annularCutoffC_pos:0<annularCutoffC:=by unfold annularCutoffC;positivity

lemma annularCutoff_smooth {d:ℕ} (x:BVSpace d) (r h:ℝ):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (annularCutoff x r h):=by
  have hSq:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun y:BVSpace d=>‖y-x‖^2):=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact radialStep_smooth.comp ((hSq.sub contDiff_const).div_const _)

lemma annularCutoff_range {d:ℕ} (x:BVSpace d) (r h:ℝ) (y:BVSpace d):
    0≤annularCutoff x r h y ∧ annularCutoff x r h y≤1:=radialStep_range _

lemma annularCutoff_one {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0<r) (hh:0<h)
    {y:BVSpace d} (hy:y∈closedBall x r):annularCutoff x r h y=1:=by
  have hD:0<(r+h)^2-r^2:=by nlinarith
  apply radialStep_one
  have hY:‖y-x‖≤r:=by simpa [mem_closedBall,dist_eq_norm] using hy
  have hsq:‖y-x‖^2≤r^2:=pow_le_pow_left₀ (norm_nonneg _) hY _
  exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) hD.le).trans (by norm_num)

lemma annularCutoff_zero {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0<r) (hh:0<h)
    {y:BVSpace d} (hy:y∉ball x (r+h)):annularCutoff x r h y=0:=by
  have hD:0<(r+h)^2-r^2:=by nlinarith
  apply radialStep_zero
  have hY:r+h≤‖y-x‖:=by simpa [mem_ball,dist_eq_norm,not_lt] using hy
  apply (le_div_iff₀ hD).mpr
  rw [one_mul]
  exact sub_le_sub_right (pow_le_pow_left₀ (by positivity:r+h≥0) hY _) _

lemma annularCutoff_support {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0<r) (hh:0<h):
    tsupport (annularCutoff x r h)⊆closedBall x (r+h):=by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  apply ball_subset_closedBall
  by_contra hn
  exact hy (annularCutoff_zero x hr hh hn)

lemma annularCutoff_compact {d:ℕ} (x:BVSpace d) {r h:ℝ} (hr:0<r) (hh:0<h):
    HasCompactSupport (annularCutoff x r h):=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (annularCutoff_support x hr hh)

lemma annularCutoff_deriv_zero_inside {d:ℕ} (x:BVSpace d) {r h:ℝ}
    (hr:0<r) (hh:0<h) {y:BVSpace d} (hy:y∈ball x r):
    fderiv ℝ (annularCutoff x r h) y=0:=by
  have H:HasFDerivAt (fun _:BVSpace d=>(1:ℝ)) (0:BVSpace d→L[ℝ]ℝ) y:=hasFDerivAt_const (1:ℝ) y
  apply HasFDerivAt.fderiv
  apply H.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  exact annularCutoff_one x hr hh (ball_subset_closedBall hz)

lemma annularCutoff_deriv_zero_outside {d:ℕ} (x:BVSpace d) {r h:ℝ}
    (hr:0<r) (hh:0<h) {y:BVSpace d} (hy:y∉closedBall x (r+h)):
    fderiv ℝ (annularCutoff x r h) y=0:=by
  have H:HasFDerivAt (fun _:BVSpace d=>(0:ℝ)) (0:BVSpace d→L[ℝ]ℝ) y:=hasFDerivAt_const (0:ℝ) y
  apply HasFDerivAt.fderiv
  apply H.congr_of_eventuallyEq
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
  exact annularCutoff_zero x hr hh (fun H=>hz (ball_subset_closedBall H))

lemma annularCutoff_deriv_bound {d:ℕ} (x:BVSpace d) {r h:ℝ}
    (hr:0<r) (hh:0<h) (y v:BVSpace d):
    |fderiv ℝ (annularCutoff x r h) y v|≤annularCutoffC/h*‖v‖:=by
  have hC:0≤annularCutoffC:=annularCutoffC_pos.le
  by_cases hy:y∈closedBall x (r+h)
  · let D:ℝ:=(r+h)^2-r^2
    have hD:0<D:=by unfold D;nlinarith
    let A:=fun z:BVSpace d=>(‖z-x‖^2-r^2)/D
    have hA:HasFDerivAt A (D⁻¹ • (2 • innerSL ℝ (y-x))) y:=by
      have H:=(((hasFDerivAt_id y).sub_const x).norm_sq.sub_const (r^2)).const_mul D⁻¹
      convert H using 1
      · funext z;unfold A;simp only [id_eq];ring
    have hφ:=((radialStep_smooth.differentiable (by norm_num) (A y)).hasFDerivAt.comp y hA)
    change |fderiv ℝ (radialStep ∘ A) y v|≤_
    rw [hφ.fderiv]
    have H1:‖fderiv ℝ radialStep (A y)‖≤radialStepC:=norm_fderiv_le_of_lipschitz ℝ radialStep_lipschitz
    have hY:‖y-x‖≤r+h:=by simpa [mem_closedBall,dist_eq_norm] using hy
    have H2:‖(D⁻¹ • (2 • innerSL ℝ (y-x))) v‖≤(2/h)*‖v‖:=by
      simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,innerSL_apply,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_nonneg hD.le,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      rw [two_smul,←two_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      have HH:=abs_real_inner_le_norm (y-x) v
      have Hdiv:(r+h)/D≤1/h:=by
        apply (div_le_div_iff₀ hD hh).mpr
        unfold D;nlinarith
      calc
        _≤D⁻¹*(2*(‖y-x‖*‖v‖)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left HH (by norm_num)) (inv_nonneg.mpr hD.le)
        _≤D⁻¹*(2*((r+h)*‖v‖)):=by gcongr
        _=2*((r+h)/D)*‖v‖:=by ring
        _≤_:=by
          have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hdiv (by norm_num:0≤(2:ℝ))) (norm_nonneg v)
          simpa only [div_eq_mul_inv,one_mul] using H
    rw [←Real.norm_eq_abs]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul H1 H2 (norm_nonneg _) (NNReal.coe_nonneg _))).trans ?_
    unfold annularCutoffC
    calc
      _=(2*(radialStepC:ℝ))*(‖v‖/h):=by ring
      _≤(2*(radialStepC:ℝ)+1)*(‖v‖/h):=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (norm_nonneg _) hh.le)
      _=_:=by ring
  · rw [annularCutoff_deriv_zero_outside x hr hh hy,ContinuousLinearMap.zero_apply,abs_zero]
    exact mul_nonneg (div_nonneg hC hh.le) (norm_nonneg _)

end
end R136
