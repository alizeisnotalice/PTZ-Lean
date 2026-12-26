import Directional.CompactSchwartz
import Directional.DyadicCancellation
import Directional.ActualStrongToWeak
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 2100000

abbrev CoordinatePair (d:ℕ):={s:Fin d×Fin d//s.1 < s.2}
def ratioLower (d:ℕ):ℝ:=1/(4*d)
def ratioInnerLower (d:ℕ):ℝ:=1/(2*d)
def ratioInnerUpper (d:ℕ):ℝ:=4*d
def ratioUpper (d:ℕ):ℝ:=8*d
def ratioCenter (d:ℕ):ℝ:=(ratioInnerLower d+ratioInnerUpper d)/2
def ratioInRadius (d:ℕ):ℝ:=(ratioInnerUpper d-ratioInnerLower d)/2
def ratioOutRadius (d:ℕ):ℝ:=ratioCenter d-ratioLower d
lemma ratioInRadius_pos {d:ℕ}(hd:0 < d):0 < ratioInRadius d:=by
  have h:1 ≤ (d:ℝ):=by exact_mod_cast hd
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  unfold ratioInRadius ratioInnerUpper ratioInnerLower
  have H:1/(2*(d:ℝ)) ≤ 1/2:=by
    rw [div_le_iff₀ (by positivity:0 < 2*(d:ℝ))]
    linarith
  linarith
lemma ratioIn_lt_out {d:ℕ}(hd:0 < d):ratioInRadius d < ratioOutRadius d:=by
  unfold ratioInRadius ratioOutRadius ratioCenter
  have h:ratioLower d < ratioInnerLower d:=by
    unfold ratioLower ratioInnerLower
    have hp:0<(d:ℝ):=by exact_mod_cast hd
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  linarith
def ratioBump {d:ℕ}(hd:0 < d):ContDiffBump (ratioCenter d):=
  ⟨ratioInRadius d,ratioOutRadius d,ratioInRadius_pos hd,ratioIn_lt_out hd⟩
lemma ratioBump_one {d:ℕ}(hd:0 < d){x:ℝ}
    (h:ratioInnerLower d ≤ x∧x ≤ ratioInnerUpper d):ratioBump hd x=1:=by
  apply (ratioBump hd).one_of_mem_closedBall
  change |x-ratioCenter d| ≤ ratioInRadius d
  unfold ratioCenter ratioInRadius
  exact abs_le.mpr (by constructor  <;>  linarith [h.1,h.2])
lemma ratioBump_nonzero_window {d:ℕ}(hd:0 < d){x:ℝ}(hx:ratioBump hd x≠0):
    ratioLower d < x ∧ x < ratioUpper d:=by
  have hmem:x∈Function.support (ratioBump hd):=hx
  rw [(ratioBump hd).support_eq] at hmem
  have h:|x-ratioCenter d| < ratioOutRadius d:=by simpa [ratioBump,Metric.mem_ball,Real.dist_eq] using hmem
  have hq:=abs_lt.mp h
  unfold ratioOutRadius at hq
  have hL:ratioLower d < x:=by linarith [hq.1]
  have hU:2*ratioCenter d-ratioLower d ≤ ratioUpper d:=by
    unfold ratioCenter ratioInnerLower ratioInnerUpper ratioLower ratioUpper
    have hdR:1 ≤ (d:ℝ):=by exact_mod_cast hd
    have hd0:0<(d:ℝ):=by exact_mod_cast hd
    have H:1/(2*(d:ℝ)) ≤ 1/2:=by
      rw [div_le_iff₀ (by positivity:0 < 2*(d:ℝ))]
      linarith
    have H':0 ≤ 1/(4*(d:ℝ)):=by positivity
    linarith
  exact ⟨hL,lt_of_lt_of_le (by linarith [hq.2]) hU⟩
lemma ratioBump_zero_zero {d:ℕ}(hd:0 < d):ratioBump hd 0=0:=by
  by_contra h
  exact (not_lt_of_ge (by unfold ratioLower;positivity)) (ratioBump_nonzero_window hd h).1

def ratioFactor {d:ℕ}(hd:0 < d)(s:CoordinatePair d)(l:ℤ)(ξ:EVec d):ℂ:=
  ratioBump hd ((2:ℝ)^(-l)*(-ξ s.val.1/ξ s.val.2))
lemma ratioFactor_bound {d:ℕ}(hd:0 < d)(s:CoordinatePair d)(l:ℤ)(ξ:EVec d):
    ‖ratioFactor hd s l ξ‖ ≤ 1:=by
  unfold ratioFactor
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ratioBump hd).nonneg]
  exact (ratioBump hd).le_one
lemma ratioFactor_measurable {d:ℕ}(hd:0 < d)(s:CoordinatePair d)(l:ℤ):Measurable (ratioFactor hd s l):=by
  unfold ratioFactor
  apply Complex.continuous_ofReal.measurable.comp
  apply (ratioBump hd).continuous.measurable.comp
  have hm (i:Fin d):Measurable (fun ξ:EVec d=> ξ i):=
    (measurable_pi_apply i).comp (EuclideanSpace.measurableEquiv (Fin d)).measurable
  exact (((hm s.val.1).neg.div (hm s.val.2)).const_mul _)

def ratioProduct {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(l:Γ → ℤ)(ξ:EVec d):ℂ:=
  ∏s:Γ,ratioFactor hd s.val (l s) ξ
lemma ratioProduct_measurable {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(l:Γ → ℤ):Measurable (ratioProduct hd Γ l):=
  Finset.univ.measurable_prod (fun s _=> ratioFactor_measurable hd s.val (l s))
lemma ratioProduct_bound {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(l:Γ → ℤ)(ξ:EVec d):
    ‖ratioProduct hd Γ l ξ‖ ≤ 1:=by
  unfold ratioProduct
  rw [norm_prod]
  exact (Finset.prod_le_prod (fun _ _=> norm_nonneg _) (fun s _=> ratioFactor_bound hd s.val (l s) ξ)).trans_eq (by simp)

def rectCutoff {d:ℕ}(ξ:EVec d):ℂ:=∏i,dyadicCutoff (ξ i)
lemma rectCutoff_support {d:ℕ}{ξ:EVec d}(h:rectCutoff ξ≠0):
    ∀i:Fin d,1/2 < |ξ i| ∧ |ξ i| < 2:=by
  intro i
  have hn:dyadicCutoff (ξ i)≠0:=by
    intro hn
    exact h (Finset.prod_eq_zero (Finset.mem_univ i) hn)
  exact ⟨lt_of_not_ge fun h=> hn (dyadicCutoff_zero_small h),lt_of_not_ge fun h=> hn (dyadicCutoff_zero_large h)⟩

def rectRatioSymbol {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ)(ξ:EVec d):ℂ:=
  rectCutoff ξ*ratioProduct hd Γ (fun s=>  -offset s) ξ

lemma rectRatioSymbol_smooth {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ):
    ContDiff ℝ ∞ (rectRatioSymbol hd Γ offset):=by
  let V:=EVec d
  have hcoord (i:Fin d):ContDiff ℝ ∞ (fun x:V=> x i):=(PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin d=> ℝ) i).contDiff
  have hRect:ContDiff ℝ ∞ (@rectCutoff d):=contDiff_prod (fun i _=> dyadicCutoff_smooth.comp (hcoord i))
  apply contDiff_iff_contDiffAt.mpr
  intro ξ
  by_cases h:∀i:Fin d,ξ i≠0
  · have hPair:∀s:Γ,ContDiffAt ℝ ∞ (ratioFactor hd s.val (-(offset s))) ξ:=by
      intro s
      unfold ratioFactor
      apply Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      apply (ratioBump hd).contDiffAt.comp ξ
      exact contDiffAt_const.mul ((hcoord s.val.val.1).contDiffAt.neg.div (hcoord s.val.val.2).contDiffAt (h s.val.val.2))
    unfold rectRatioSymbol ratioProduct
    exact hRect.contDiffAt.mul (contDiffAt_prod (fun s _=> hPair s))
  push_neg at h
  obtain ⟨i,hi⟩:=h
  have hEq:rectRatioSymbol hd Γ offset=ᶠ[𝓝 ξ] (fun _=> (0:ℂ)):=by
    have hc:Continuous (fun x:V=> x i):=(hcoord i).continuous
    have hCA:ContinuousAt (fun x:V=> |x i|) ξ:=hc.abs.continuousAt
    have H0:Iio (1/2:ℝ)∈𝓝 (|ξ i|):=Iio_mem_nhds (by rw [hi,abs_zero];norm_num)
    have H:∀ᶠ x in 𝓝 ξ,|x i|<1/2:=hCA.tendsto H0
    filter_upwards [H] with x hx
    unfold rectRatioSymbol rectCutoff
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (dyadicCutoff_zero_small hx.le),zero_mul]
  exact contDiffAt_const.congr_of_eventuallyEq hEq

lemma rectRatioSymbol_compact {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ):
    HasCompactSupport (rectRatioSymbol hd Γ offset):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:EVec d) (2*Real.sqrt d))
  intro ξ hξ
  have hRect:rectCutoff ξ≠0:=by intro h;exact hξ (by simp [rectRatioSymbol,h])
  have hP:∀i:Fin d,|ξ i| ≤ 2:=fun i=> (rectCutoff_support hRect i).2.le
  rw [Metric.mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
  have hsum:∑i:Fin d,‖ξ i‖^2 ≤ 4*(d:ℝ):=by
    calc
      _ ≤ ∑i:Fin d,(4:ℝ):=Finset.sum_le_sum fun i _=> by
        rw [Real.norm_eq_abs]
        nlinarith [hP i,abs_nonneg (ξ i)]
      _=_:=by simp [mul_comm]
  calc
    _ ≤ √(4*(d:ℝ)):=Real.sqrt_le_sqrt hsum
    _=2*√(d:ℝ):=by rw [Real.sqrt_mul (by norm_num:0 ≤ (4:ℝ))];norm_num

def rectRatioSchwartz {d:ℕ}(hd:0 < d)(Γ:Finset (CoordinatePair d))(offset:Γ → ℤ):SchwartzMap (EVec d) ℂ:=
  smoothCompactSchwartz (rectRatioSymbol hd Γ offset) (rectRatioSymbol_smooth hd Γ offset) (rectRatioSymbol_compact hd Γ offset)

end
end Directional
