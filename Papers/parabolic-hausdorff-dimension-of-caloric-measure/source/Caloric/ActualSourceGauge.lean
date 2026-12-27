import Caloric.ActualPeriodicGaugeTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Dilation

/-! Actual source logarithmic gauge, including its zero value
at diameter zero, local scaling, Frostman domination and
source-positive-dimension consequence. This is the genuine
Measure.mkMetric of the Euclidean parabolic metric, not a
surrogate covering exponent. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Real Metric Function Asymptotics
set_option maxHeartbeats 1800000

def sourceGaugeReal (s A r:ℝ):ℝ:=r^s*(log (exp 1/r))^A

def sourceGaugeCost (s A:ℝ)(d:ℝ≥0∞):ℝ≥0∞:=
  if d=0 then 0 else if d=⊤ then ⊤ else ENNReal.ofReal (sourceGaugeReal s A d.toReal)

def sourceGaugeHausdorff {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    (s A:ℝ):Measure X:=actualGaugeHausdorff (sourceGaugeCost s A)

theorem sourceGaugeCost_ofReal {s A r:ℝ}(hr:0<r):
    sourceGaugeCost s A (ENNReal.ofReal r)=ENNReal.ofReal (sourceGaugeReal s A r):=by
  unfold sourceGaugeCost
  rw [if_neg (ne_of_gt (ENNReal.ofReal_pos.mpr hr)),if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr.le]

theorem sourceGaugeReal_nonneg (s A:ℝ){r:ℝ}(hr:0<r)(hr1:r≤1):0≤sourceGaugeReal s A r:=by
  have hLog:log (exp 1/r)=1-log r:=by rw [log_div (exp_pos _).ne' hr.ne',log_exp]
  unfold sourceGaugeReal
  rw [hLog]
  exact mul_nonneg (rpow_nonneg hr.le _) (rpow_nonneg (by linarith [log_nonpos hr.le hr1]) _)

/-- Local scale comparison for every fixed positive ratio. -/
theorem sourceGaugeReal_scale_le {s A lam r:ℝ}(hs:0≤s)(hA:0≤A)(hlam:0<lam)(hr:0<r)
    (hr1:r≤1)(hlamr:lam*r≤1):
    sourceGaugeReal s A (lam*r)≤(lam^s*(1+|log lam|)^A)*sourceGaugeReal s A r:=by
  have hLog:log (exp 1/r)=1-log r:=by rw [log_div (exp_pos _).ne' hr.ne',log_exp]
  have hLoglam:log (exp 1/(lam*r))=log (exp 1/r)-log lam:=by
    rw [log_div (exp_pos _).ne' (mul_ne_zero hlam.ne' hr.ne'),log_mul hlam.ne' hr.ne',hLog,log_exp];ring
  have hL:1≤log (exp 1/r):=by rw [hLog];linarith [log_nonpos hr.le hr1]
  have hN:0≤log (exp 1/(lam*r)):=by
    rw [log_div (exp_pos _).ne' (mul_ne_zero hlam.ne' hr.ne'),log_exp]
    linarith [log_nonpos (by positivity:0≤lam*r) hlamr]
  have hBound:log (exp 1/(lam*r))≤(1+|log lam|)*log (exp 1/r):=by
    rw [hLoglam]
    nlinarith [mul_nonneg (abs_nonneg (log lam)) (sub_nonneg.2 hL),neg_le_abs (log lam)]
  unfold sourceGaugeReal
  rw [mul_rpow hlam.le hr.le]
  have hPow:=rpow_le_rpow hN hBound hA
  rw [mul_rpow (by positivity) (by linarith)] at hPow
  calc
    _≤(lam^s*r^s)*((1+|log lam|)^A*(log (exp 1/r))^A):=mul_le_mul_of_nonneg_left hPow (by positivity)
    _=_:=by ring

theorem sourceGaugeReal_double_le {s A r:ℝ}(hs:0≤s)(hA:0≤A)(hr:0<r)(h2:2*r≤1):
    sourceGaugeReal s A (2*r)≤2^s*sourceGaugeReal s A r:=by
  have hr1:r≤1:=by linarith
  have hL:log (exp 1/(2*r))≤log (exp 1/r):=
    log_le_log (by positivity) (div_le_div_of_nonneg_left (exp_pos _).le hr (by linarith))
  have hN:0≤log (exp 1/(2*r)):=by
    rw [log_div (exp_pos _).ne' (by positivity:2*r≠0),log_exp]
    linarith [log_nonpos (by positivity:0≤2*r) h2]
  unfold sourceGaugeReal
  rw [mul_rpow (by norm_num:0≤(2:ℝ)) hr.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rpow_le_rpow hN hL hA) (by positivity)) (by positivity)

/-- The logarithmic factor is dominated by every negative
power at zero, yielding the true positive-exponent limit. -/
theorem sourceGaugeReal_small_power {s A t:ℝ}(hA:0≤A)(hts:t<s):
    ∀ᶠr:ℝ in 𝓝[>] 0,sourceGaugeReal s A r≤(2:ℝ)^A*r^t:=by
  have hO:=isLittleO_abs_log_rpow_rpow_nhdsGT_zero A (s:=t-s) (by linarith)
  have hBound:=hO.bound (by norm_num:0<(1:ℝ))
  have hLog:=Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1:ℝ))
  filter_upwards [hBound,hLog,Ioo_mem_nhdsGT (by norm_num:0<(1:ℝ))] with r hb hlog hr
  have hr0:0<r:=hr.1
  have hlog':log r≤-1:=hlog
  have hlog0:log r≤0:=hlog'.trans (by norm_num)
  have hL:1≤|log r|:=by rw [abs_of_nonpos hlog0];linarith
  have hEq:log (exp 1/r)=1-log r:=by rw [log_div (exp_pos _).ne' hr0.ne',log_exp]
  have hLE:log (exp 1/r)≤2*|log r|:=by rw [hEq,abs_of_nonpos (by linarith)];linarith
  have hN:0≤log (exp 1/r):=by rw [hEq];linarith
  have hb':|log r|^A≤r^(t-s):=by
    have ha:0≤|log r|^A:=rpow_nonneg (abs_nonneg _) _
    have hrpow:0≤r^(t-s):=rpow_nonneg hr0.le _
    simpa only [Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hrpow,one_mul] using hb
  unfold sourceGaugeReal
  calc
    _≤r^s*(2*|log r|)^A:=mul_le_mul_of_nonneg_left (rpow_le_rpow hN hLE hA) (by positivity)
    _=2^A*(r^s*|log r|^A):=by rw [mul_rpow (by norm_num:0≤(2:ℝ)) (abs_nonneg _)];ring
    _≤2^A*(r^s*r^(t-s)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb' (by positivity)) (by positivity)
    _=2^A*r^t:=by rw [←rpow_add hr0,show s+(t-s)=t by ring]

theorem sourceGaugeReal_tendsto_zero {s A:ℝ}(hs:0<s)(hA:0≤A):
    Tendsto (sourceGaugeReal s A) (𝓝[>] 0) (𝓝 0):=by
  have hEv:=sourceGaugeReal_small_power (s:=s) (A:=A) (t:=s/2) hA (by linarith)
  have hT0:Tendsto (fun r:ℝ=>r^(s/2)) (𝓝[>] 0) (𝓝 0):=by
    have hC:=Real.continuousAt_rpow_const (0:ℝ) (s/2) (Or.inr (by positivity))
    have h:=hC.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)
    simpa [Real.zero_rpow (by positivity: s/2≠0)] using h
  have hT:Tendsto (fun r:ℝ=>(2:ℝ)^A*r^(s/2)) (𝓝[>] 0) (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=(2:ℝ)^A)).mul hT0
  apply squeeze_zero' _ hEv hT
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:0<(1:ℝ))] with r hr
  exact sourceGaugeReal_nonneg s A hr.1 hr.2.le

/-- Exact Frostman receiver, arbitrary all-center ball
bound of the manuscript. Actual outer measures dominate
on every sufficiently small-diameter set. -/
theorem actualSourceGauge_ball_domination {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    (μ:Measure X){s A C δ:ℝ}(hs:0<s)(hA:0≤A)(hC:0<C)(hδ:0<δ)
    (hBall:∀x:X,∀r:ℝ,0 < r → r < δ → μ (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r)):
    μ≤ENNReal.ofReal (C*2^s)•sourceGaugeHausdorff s A:=by
  let c:=ENNReal.ofReal (C*2^s)
  let g:=sourceGaugeCost s A
  have hc:c≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hSingleton(x:X):μ {x}=0:=by
    have hT:Tendsto (fun r:ℝ=>ENNReal.ofReal (C*sourceGaugeReal s A r)) (𝓝[>] 0) (𝓝 0):=by
      have h:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=C)).mul (sourceGaugeReal_tendsto_zero hs hA))
      rw [mul_zero,ENNReal.ofReal_zero] at h
      change Tendsto (fun r:ℝ=>ENNReal.ofReal (C*sourceGaugeReal s A r)) (𝓝[>] 0) (𝓝 0) at h
      exact h
    apply le_antisymm _ zero_le
    apply ge_of_tendsto hT
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr.1))).trans (hBall x r hr.1 hr.2)
  let ε:=min (δ/4) (1/4:ℝ)
  have hε:0<ε:=lt_min (by positivity) (by norm_num)
  have hε0:0<ENNReal.ofReal ε:=ENNReal.ofReal_pos.mpr hε
  have hOuter:μ.toOuterMeasure≤OuterMeasure.mkMetric (c•g):=by
    apply OuterMeasure.le_mkMetric _ _ (ENNReal.ofReal ε) hε0
    intro S hS
    change μ S≤c*g (ediam S)
    by_cases hEmpty:S=∅
    · rw [hEmpty,measure_empty];exact zero_le
    obtain ⟨x,hx⟩:=Set.nonempty_iff_ne_empty.mpr hEmpty
    by_cases hZero:ediam S=0
    · have hSub:S⊆{x}:=by
        intro y hy
        have hDist:edist y x≤0:=(edist_le_ediam_of_mem hy hx).trans_eq hZero
        exact (eq_of_edist_eq_zero (le_antisymm hDist zero_le))
      exact ((measure_mono hSub).trans_eq (hSingleton x)).trans zero_le
    · have hDTop:ediam S≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
      let d:ℝ:=(ediam S).toReal
      have hd:0<d:=ENNReal.toReal_pos hZero hDTop
      have hD:d≤ε:=by
        have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
        simpa only [ENNReal.toReal_ofReal hε.le] using h
      have h2:2*d≤1:=by linarith [hD.trans (min_le_right _ _)]
      have hδ2:2*d<δ:=by linarith [hD.trans (min_le_left _ _)]
      have hSub:S⊆ball x (2*d):=by
        intro y hy
        have hDist:dist y x≤d:=by
          have h:=ENNReal.toReal_mono hDTop (edist_le_ediam_of_mem hy hx)
          rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at h
          exact h
        change dist y x<2*d
        exact hDist.trans_lt (by linarith only [hd])
      have hBall' := (measure_mono hSub).trans (hBall x (2*d) (by positivity) hδ2)
      apply hBall'.trans
      have he:ENNReal.ofReal d=ediam S:=ENNReal.ofReal_toReal hDTop
      rw [←he,show g=sourceGaugeCost s A from rfl,sourceGaugeCost_ofReal hd]
      unfold c
      rw [←ENNReal.ofReal_mul (by positivity:0≤C*2^s)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sourceGaugeReal_double_le hs.le hA hd h2) hC.le
  rw [OuterMeasure.mkMetric_smul _ ENNReal.ofReal_ne_top hc] at hOuter
  intro S
  change μ.toOuterMeasure S≤c*actualGaugeHausdorff g S
  unfold actualGaugeHausdorff
  rw [←OuterMeasure.coe_mkMetric]
  exact hOuter S

theorem actualSourceGauge_ball_ac {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    (μ:Measure X){s A C δ:ℝ}(hs:0<s)(hA:0≤A)(hC:0<C)(hδ:0<δ)
    (hBall:∀x:X,∀r:ℝ,0 < r → r < δ → μ (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r)):
    μ≪sourceGaugeHausdorff s A:=by
  intro E hE
  have h:=actualSourceGauge_ball_domination μ hs hA hC hδ hBall E
  change μ E≤ENNReal.ofReal (C*2^s)*sourceGaugeHausdorff s A E at h
  rw [hE,mul_zero] at h
  exact le_antisymm h zero_le

/-- General exact similitude cover transport. The cutoff changes
by the positive dilation ratio; the metric outer measure is
the real diameter-based construction. -/
theorem actualGauge_dilation_comap_le {X Y:Type*}[MetricSpace X][MetricSpace Y]
    (g:ℝ≥0∞→ℝ≥0∞)(f:X→ᵈY)(hSur:Surjective f):
    OuterMeasure.comap f (OuterMeasure.mkMetric g)≤
      OuterMeasure.mkMetric (fun d=>(g ((Dilation.ratio f:ℝ≥0∞)*d))) :=by
  let lam:ℝ≥0∞:=Dilation.ratio f
  have hlam0:lam≠0:=ENNReal.coe_ne_zero.mpr (Dilation.ratio_ne_zero f)
  have hlamT:lam≠⊤:=ENNReal.coe_ne_top
  simp only [OuterMeasure.mkMetric,OuterMeasure.mkMetric',OuterMeasure.mkMetric'.pre,OuterMeasure.comap_iSup]
  apply iSup_le
  intro ε
  apply iSup_le
  intro hε
  rw [OuterMeasure.comap_boundedBy _ (Or.inr hSur)]
  refine le_iSup₂_of_le (ε/lam) (ENNReal.div_pos hε.ne' hlamT) ?_
  apply le_of_eq
  congr 1 with S
  apply extend_congr
  · rw [Dilation.ediam_image]
    change lam*ediam S≤ε↔ediam S≤ε/lam
    rw [mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hlam0) (Or.inl hlamT)).symm
  · intro _ _
    rw [Dilation.ediam_image]

theorem sourceGaugeCost_dilation_bound {s A:ℝ}(hs:0≤s)(hA:0≤A)
    {lam:ℝ≥0}(hlam:0<lam):
    (fun d=>sourceGaugeCost s A ((lam:ℝ≥0∞)*d)) ≤ᶠ[𝓝[≥] 0]
      (ENNReal.ofReal ((lam:ℝ)^s*(1+|log (lam:ℝ)|)^A))•sourceGaugeCost s A:=by
  let L:ℝ:=lam
  let ε:ℝ:=min 1 L⁻¹
  have hL:0<L:=hlam
  have hε:0<ε:=lt_min one_pos (inv_pos.mpr hL)
  filter_upwards [Ico_mem_nhdsGE (ENNReal.ofReal_pos.mpr hε)] with d hd
  by_cases h0:d=0
  · rw [h0,mul_zero]
    simp [sourceGaugeCost]
  · have hdTop:d≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd.2.le
    let r:=d.toReal
    have hr:0<r:=ENNReal.toReal_pos h0 hdTop
    have hR:r≤ε:=by
      have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hd.2.le
      simpa only [ENNReal.toReal_ofReal hε.le] using h
    have hr1:r≤1:=hR.trans (min_le_left _ _)
    have hlamr:L*r≤1:=by
      calc
        _≤L*L⁻¹:=mul_le_mul_of_nonneg_left (hR.trans (min_le_right _ _)) hL.le
        _=1:=mul_inv_cancel₀ hL.ne'
    have he:ENNReal.ofReal r=d:=ENNReal.ofReal_toReal hdTop
    have hLc:(lam:ℝ≥0∞)=ENNReal.ofReal L:=by simp [L]
    rw [←he,hLc,←ENNReal.ofReal_mul hL.le,sourceGaugeCost_ofReal (mul_pos hL hr)]
    change ENNReal.ofReal (sourceGaugeReal s A (L*r))≤
      ENNReal.ofReal (L^s*(1+|log L|)^A)*sourceGaugeCost s A (ENNReal.ofReal r)
    rw [sourceGaugeCost_ofReal hr]
    change ENNReal.ofReal (sourceGaugeReal s A (L*r))≤
      ENNReal.ofReal (L^s*(1+|log L|)^A)*ENNReal.ofReal (sourceGaugeReal s A r)
    rw [←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sourceGaugeReal_scale_le hs hA hL hr hr1 hlamr)

/-- Exact local logarithmic-gauge null invariance under each fixed
surjective parabolic similitude (no uniform-ratio assertion). -/
theorem actualSourceGauge_dilation_image_null {X Y:Type*}
    [MetricSpace X][MeasurableSpace X][BorelSpace X]
    [MetricSpace Y][MeasurableSpace Y][BorelSpace Y]
    {s A:ℝ}(hs:0≤s)(hA:0≤A)(f:X→ᵈY)(hSur:Surjective f)
    {S:Set X}(hNull:(sourceGaugeHausdorff s A:Measure X) S=0):
    (sourceGaugeHausdorff s A:Measure Y) (f '' S)=0:=by
  let lam:ℝ≥0:=Dilation.ratio f
  have hlam:0<lam:=Dilation.ratio_pos f
  let c:ℝ≥0∞:=ENNReal.ofReal ((lam:ℝ)^s*(1+|log (lam:ℝ)|)^A)
  have hc:c≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hcT:c≠⊤:=ENNReal.ofReal_ne_top
  let g:=sourceGaugeCost s A
  have hCmp:(OuterMeasure.mkMetric (fun d=>g ((lam:ℝ≥0∞)*d)):OuterMeasure X)≤c•OuterMeasure.mkMetric g:=
    OuterMeasure.mkMetric_mono_smul hcT hc (sourceGaugeCost_dilation_bound hs hA hlam)
  change (Measure.mkMetric g:Measure Y) (f '' S)=0
  rw [←OuterMeasure.coe_mkMetric,←OuterMeasure.comap_apply]
  apply le_antisymm _ zero_le
  have he:OuterMeasure.mkMetric g S=0:=by
    rw [OuterMeasure.coe_mkMetric]
    exact hNull
  exact (((actualGauge_dilation_comap_le g f hSur).trans hCmp) S).trans_eq (by simp [he])

end Caloric.Actual
