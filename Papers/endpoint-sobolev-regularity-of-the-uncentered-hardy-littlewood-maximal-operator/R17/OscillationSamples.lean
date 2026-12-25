import R17.MaximalOscillation
import R17.OscillationMoment

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Fixed probability bump average in an actual ball, with density
bounded by C times normalized Lebesgue. Its centered/subtracted value
is controlled by the same local maximal operator as the signed bands. -/
theorem weightedSample_local_abs_le_max {g q:X d→ℝ} (hg:Continuous g)
    (hq:Measurable q) (hqi:Integrable q volume)
    (hqn:∀z,0≤q z) (hqm:∫z,q z ∂volume=1)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B C:ℝ} (hB:0≤B) (hb:∀z∈U,|g z-c₀|≤B)
    (hC:0≤C) {α r:ℝ} {x y:X d} (hr:0<r) (hxy:dist y x≤α*r)
    (hball:ball y r⊆U) (hqS:Function.support q⊆ball y r)
    (hqb:∀z,q z≤C/(volume (ball y r)).toReal):
    |(∫z,q z*g z ∂volume)-c₀|≤ C*maxReal α (U.indicator (fun z=>|g z-c₀|)) x := by
  let f:=U.indicator fun z=>|g z-c₀|
  have hf0:∀z,0≤f z:=fun z=>indicator_nonneg (fun _ _=>abs_nonneg _) z
  have hfb:∀z,f z≤B:=by
    intro z
    by_cases hz:z∈U
    · exact (indicator_of_mem hz _).trans_le (hb z hz)
    · exact (indicator_of_notMem hz _).trans_le hB
  have htop:(R136.posMax α (fun z=>ENNReal.ofReal (f z)) x)≠⊤:=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (posMax_bounded hB hfb α x)
  have hV:0<(volume (ball y r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
  have hI:Integrable (fun z=>q z*(g z-c₀)) volume:=by
    apply (hqi.const_mul B).mono' (hq.mul (hg.measurable.sub measurable_const)).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    by_cases hz:q z=0
    · simp [hz]
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hqn z)]
      exact (mul_le_mul_of_nonneg_left (hb z (hball (hqS hz))) (hqn z)).trans_eq (mul_comm _ _)
  have hqg:Integrable (fun z=>q z*g z) volume:=by
    convert hI.add (hqi.mul_const c₀) using 1
    funext z
    change q z*g z=q z*(g z-c₀)+q z*c₀
    ring
  have he:(∫z,q z*(g z-c₀) ∂volume)=(∫z,q z*g z ∂volume)-c₀:=by
    simp_rw [mul_sub]
    rw [integral_sub hqg (hqi.mul_const _),integral_mul_const,hqm,one_mul]
  rw [←he]
  have hIball:IntegrableOn (fun z=>|g z-c₀|) (ball y r) volume :=
    (hg.sub continuous_const).abs.continuousOn.integrableOn_compact (isCompact_closedBall y r) |>.mono_set ball_subset_closedBall
  have hdom:∀z,‖q z*(g z-c₀)‖≤(ball y r).indicator (fun z=>C/(volume (ball y r)).toReal*|g z-c₀|) z:=by
    intro z
    by_cases hz:z∈ball y r
    · rw [indicator_of_mem hz,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hqn z)]
      exact mul_le_mul_of_nonneg_right (hqb z) (abs_nonneg _)
    · have hq0:q z=0:=by
        exact not_not.mp (fun hne=>hz (hqS hne))
      simp [hq0,indicator_of_notMem hz]
  have hII:Integrable ((ball y r).indicator (fun z=>C/(volume (ball y r)).toReal*|g z-c₀|)) volume:=by
    rw [integrable_indicator_iff measurableSet_ball]
    exact hIball.const_mul _
  have H:|(∫z,q z*(g z-c₀) ∂volume)|≤
      C*((∫z in ball y r,|g z-c₀| ∂volume)/(volume (ball y r)).toReal):=by
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hI.norm hII hdom).trans_eq ?_)
    rw [integral_indicator measurableSet_ball,integral_const_mul]
    ring
  refine H.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have H2 : ∫⁻z in ball y r,ENNReal.ofReal (f z) ∂volume=
      ENNReal.ofReal (∫z in ball y r,|g z-c₀| ∂volume):=by
    rw [ofReal_integral_eq_lintegral_ofReal hIball (Eventually.of_forall fun _=>abs_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [show f z=|g z-c₀| from indicator_of_mem (hball hz) _]
  have H3 : ENNReal.ofReal ((∫z in ball y r,|g z-c₀| ∂volume)/(volume (ball y r)).toReal)≤
      R136.posMax α (fun z=>ENNReal.ofReal (f z)) x:=by
    refine (le_of_eq ?_).trans (R136.posAvg_le_max hr hxy)
    unfold R136.posBallAvg
    rw [ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne,H2]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp H3

variable {I:Type*} [Fintype I] [Nonempty I]

/-- Diameter of a literal finite sample family (all pairs of actual
values); this is the source v_k after taking all finer G,H,W values. -/
def finiteSampleDiameter (F:I→X d→ℝ) (x:X d):ℝ :=
    sSup (Set.range fun p:I×I=>|F p.1 x-F p.2 x|)

lemma finiteSampleDiameter_le {F:I→X d→ℝ} {x:X d} {c M:ℝ}
    (h:∀i,|F i x-c|≤M):
    finiteSampleDiameter F x≤2*M := by
  unfold finiteSampleDiameter
  apply csSup_le (Set.range_nonempty _)
  rintro t ⟨p,rfl⟩
  have H := abs_sub (F p.1 x-c) (F p.2 x-c)
  rw [sub_sub_sub_cancel_right] at H
  linarith [h p.1,h p.2]

theorem finiteSampleDiameter_integral_bound {F:I→X d→ℝ} {Q U:Set (X d)}
    (hQ:MeasurableSet Q) (hU:MeasurableSet U)
    {g:X d→ℝ} (hg:Measurable g) (c:ℝ)
    (hI:Integrable (U.indicator (fun x=>|g x-c|)) volume)
    {α p A:ℝ} (hα:0≤α) (hp:1<p) (hA:0≤A)
    (hv:∀x∈Q,∀i,|F i x-c|≤A*maxReal α (U.indicator (fun y=>|g y-c|)) x)
    (E:ℝ≥0∞) (hE:realMomentNorm (volume.restrict U) p (fun x=>g x-c)≤E) :
    (∫⁻ x in Q,ENNReal.ofReal (finiteSampleDiameter F x) ∂volume)≤
      ENNReal.ofReal (2*A)*volume Q^((p-1)/p)*(maximalStrongConstant d α p)^(1/p)*E := by
  apply potential_to_maximal_oscillation hQ hU hg c hI hα hp (by positivity:0≤2*A) _ E hE
  intro x hx
  exact (finiteSampleDiameter_le (hv x hx)).trans_eq (by ring)

end
end R17
