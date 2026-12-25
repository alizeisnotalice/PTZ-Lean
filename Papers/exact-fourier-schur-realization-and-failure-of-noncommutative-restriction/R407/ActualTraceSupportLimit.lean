import R407.ActualTraceL2Tails
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

/-- On a single finite trace carrier, actual L2 convergence plus a uniform
operator norm bound implies convergence of actual trace-p moments, for all p>0. -/
theorem supportedMoment_tendsto_zero (Y:ℕ→OrbitOp (Γ:=Γ) D)(Q:OrbitOp (Γ:=Γ) D)
    (hY:∀n,Y n∈TrueOrbitVNSet D hD)(hQ:0≤Q)(hQf:localizedTraceWeight D hD Q≠∞)
    (hYQ:∀n,Y n*Q=Y n)(M:ℝ)(hM:∀n,‖Y n‖≤M){p:ℝ}(hp:0<p)
    (h2:Tendsto (fun n=>actualTraceMoment D hD 2 (Y n)) atTop (𝓝 0)):
    Tendsto (fun n=>actualTraceMoment D hD p (Y n)) atTop (𝓝 0) := by
  by_cases hp2:p≤2
  · apply tendsto_order.mpr
    constructor
    · intro a ha
      exact (not_lt_of_ge (zero_le a) ha).elim
    · intro b hb
      let b0:ℝ≥0∞:=min b 1
      have hb0:0<b0:=lt_min hb (by norm_num)
      have hb0f:b0≠∞:=ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
      let η (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
      have hη (n:ℕ):0<η n:=by unfold η;positivity
      have hηlim:Tendsto η atTop (𝓝 0):=by
        unfold η
        exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have ht:Tendsto (fun n=>ENNReal.ofReal ((η n)^(p/2))) atTop (𝓝 0):=by
        have hh:Continuous (fun t:ℝ=>ENNReal.ofReal (t^(p/2))):=ENNReal.continuous_ofReal.comp
          (Real.continuous_rpow_const (by positivity))
        have he:=hh.continuousAt.tendsto.comp hηlim
        simpa only [Function.comp_apply,Real.zero_rpow (show p/2≠0 by positivity),ENNReal.ofReal_zero] using he
      have ht':Tendsto (fun n=>ENNReal.ofReal ((η n)^(p/2))*localizedTraceWeight D hD Q) atTop (𝓝 0):=by
        simpa only [zero_mul] using ENNReal.Tendsto.mul_const ht (Or.inr hQf)
      obtain ⟨k,hk⟩:=((tendsto_order.mp ht').2 (b0/2) (ENNReal.half_pos (ne_of_gt hb0))).exists
      have hh:Tendsto (fun n=>ENNReal.ofReal ((η k)^(p/2-1))*actualTraceMoment D hD 2 (Y n)) atTop (𝓝 0):=by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
      filter_upwards [(tendsto_order.mp hh).2 (b0/2) (ENNReal.half_pos (ne_of_gt hb0))] with n hn
      apply (supportedMoment_small_le D hD (Y n) Q (hY n) hQ (hYQ n) hp hp2 (hη k)).trans_lt
      exact (ENNReal.add_lt_add hk hn).trans_le (by rw [ENNReal.add_halves];exact min_le_left _ _)
  · have hh:Tendsto (fun n=>ENNReal.ofReal ((M^2+1)^(p/2-1))*actualTraceMoment D hD 2 (Y n)) atTop (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _=>zero_le _)
      (fun n=>largeMoment_le_square D hD (Y n) (le_of_lt (lt_of_not_ge hp2)) (hM n))

/-- A bounded continuous high-pass cutoff has genuine two-sided positive
support of finite trace. This is derived from the original trace-p moment. -/
theorem actual_cutoff_finite_carriers (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)
    {p:ℝ}(hp:0<p)(hTf:actualTraceMoment D hD p T≠∞)(n:ℕ):
    let X:=T*cfc (traceHighPass n) (star T*T)
    let Q:=cfc (traceHighCarrier n) (star T*T)
    let Q':=cfc (traceHighCarrier n) (T*star T)
    X∈TrueOrbitVNSet D hD ∧ 0≤Q ∧ 0≤Q' ∧
      X*Q=X ∧ Q'*X=X ∧ localizedTraceWeight D hD Q≠∞ ∧ localizedTraceWeight D hD Q'≠∞ := by
  let B:=star T*T
  let C:=T*star T
  have hB:0≤B:=star_mul_self_nonneg T
  have hC:0≤C:=mul_star_self_nonneg T
  have hBm:B∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ (tensorVN_star_mem_general D hD T hT) hT
  have hCm:C∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ hT (tensorVN_star_mem_general D hD T hT)
  let F:=cfc (traceHighPass n) B
  let X:=T*F
  let Q:=cfc (traceHighCarrier n) B
  let Q':=cfc (traceHighCarrier n) C
  have hQ:0≤Q:=cfc_nonneg (fun t _=>traceHighCarrier_nonneg n t)
  have hQ':0≤Q':=cfc_nonneg (fun t _=>traceHighCarrier_nonneg n t)
  have hFQ:F*Q=F:=by
    unfold F Q
    rw [←cfc_mul (traceHighPass n) (traceHighCarrier n) B (traceHighPass_cont n).continuousOn (traceHighCarrier_cont n).continuousOn]
    apply cfc_congr
    intro t ht
    exact (mul_comm _ _).trans (traceHighCarrier_mul_pass n t)
  have hXQ:X*Q=X:=by unfold X; rw [mul_assoc,hFQ]
  have hQT:Q'*T=T*Q:=by
    symm
    exact actual_cfc_intertwine T B C (IsSelfAdjoint.of_nonneg hB) (IsSelfAdjoint.of_nonneg hC)
      (by unfold B C;exact (mul_assoc _ _ _).symm) (traceHighCarrier n) (traceHighCarrier_cont n)
  have hQF:Q*F=F:=by
    unfold Q F
    rw [←cfc_mul (traceHighCarrier n) (traceHighPass n) B (traceHighCarrier_cont n).continuousOn (traceHighPass_cont n).continuousOn]
    exact cfc_congr (fun t _=>traceHighCarrier_mul_pass n t)
  have hQX:Q'*X=X:=by unfold X;rw [←mul_assoc,hQT,mul_assoc,hQF]
  let r:=p/2
  have hr:0<r:=by unfold r;linarith
  have hcarrier (A:OrbitOp (Γ:=Γ) D)(hA:0≤A):
      localizedTraceWeight D hD (cfc (traceHighCarrier n) A)≤
        ENNReal.ofReal ((2*((n:ℝ)+1))^r)*localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) A) := by
    have hle:cfc (traceHighCarrier n) A≤cfc (fun t:ℝ=>((2*((n:ℝ)+1))^r)*t^r) A:=by
      apply (cfc_le_iff _ _ A (traceHighCarrier_cont n).continuousOn
        (continuous_const.mul (Real.continuous_rpow_const hr.le)).continuousOn (IsSelfAdjoint.of_nonneg hA)).mpr
      intro t ht
      exact traceHighCarrier_bound hr n (spectrum_nonneg_of_nonneg hA ht)
    rw [cfc_const_mul _ _ _ (Real.continuous_rpow_const hr.le).continuousOn] at hle
    exact (actual_trace_mono_order D hD _ _ hle).trans_eq
      (actual_real_smul_trace D hD _ (Real.rpow_nonneg (by positivity) _) _)
  have hQf:localizedTraceWeight D hD Q≠∞:=ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTf) (hcarrier B hB)
  have hCf:localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) C)≠∞:=by
    rw [←localizedTraceWeight_power_cycle D hD T hT hr]
    exact hTf
  have hQ'f:localizedTraceWeight D hD Q'≠∞:=ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCf) (hcarrier C hC)
  exact ⟨actual_bicomm_mul _ hT (tensor_cfc_mem_of_bicommutant _ B hBm (IsSelfAdjoint.of_nonneg hB) _ (traceHighPass_cont n)),
    hQ,hQ',hXQ,hQX,hQf,hQ'f⟩
end
end R407
