import R407.ActualContinuousCutoff
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma spectral_power_bound (B:OrbitOp (Γ:=Γ) D)(hB:0≤B){r M:ℝ}(hr:0<r)(hM:‖B‖≤M)
    (t:ℝ)(ht:t∈spectrum ℝ B):
    t^r≤M^r := by
  have hnorm:‖t‖≤‖B‖:=IsometricContinuousFunctionalCalculus.norm_spectrum_le B ht (IsSelfAdjoint.of_nonneg hB)
  have ht0:=spectrum_nonneg_of_nonneg hB ht
  rw [Real.norm_eq_abs,abs_of_nonneg ht0] at hnorm
  exact Real.rpow_le_rpow ht0 (hnorm.trans hM) hr.le

lemma supported_square_eq (Y Q:OrbitOp (Γ:=Γ) D)(hQ:0≤Q)(hYQ:Y*Q=Y):
    Q*(star Y*Y)=star Y*Y := by
  have he:=congrArg star hYQ
  rw [StarMul.star_mul,(IsSelfAdjoint.of_nonneg hQ).star_eq] at he
  rw [←mul_assoc,he]

/-- Finite trace positive support carrier gives a genuine trace-p
moment bound, with no support projection calculus. -/
theorem supportedMoment_bound (Y Q:OrbitOp (Γ:=Γ) D)
    (hQ:0≤Q)(hYQ:Y*Q=Y){p:ℝ}(hp:0<p):
    actualTraceMoment D hD p Y≤ENNReal.ofReal (‖Y‖^p)*localizedTraceWeight D hD Q := by
  let B:=star Y*Y
  have hB:0≤B:=star_mul_self_nonneg Y
  have hM:‖B‖≤‖Y‖^2:=by
    unfold B
    have he:‖star Y‖=‖Y‖:=ContinuousLinearMap.adjoint.norm_map _
    exact (norm_mul_le _ _).trans (by rw [he,pow_two])
  have he:cfc (fun t:ℝ=>t^(p/2)) B≤((‖Y‖^p:ℝ):ℂ)•Q := by
    apply actual_cfc_support_bound B Q hB hQ (supported_square_eq D Y Q hQ hYQ)
      _ (Real.continuous_rpow_const (by positivity)) (Real.zero_rpow (by positivity:p/2≠0))
    intro t ht
    have h:=spectral_power_bound D B hB (show 0<p/2 by linarith) hM t ht
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)] at h
    norm_num at h
    rw [show (2:ℝ)*(p/2)=p by ring] at h
    exact h
  exact (actual_trace_mono_order D hD _ _ he).trans_eq
    (actual_real_smul_trace D hD _ (Real.rpow_nonneg (norm_nonneg _) _) Q)

def supportFactor (n:ℕ)(t:ℝ):ℝ:=max t 0/(max t 0+1/((n:ℝ)+1))
lemma supportFactor_cont (n:ℕ):Continuous (supportFactor n) := by
  unfold supportFactor
  exact (continuous_id.max continuous_const).div (by fun_prop)
    (fun x=>by have h:0≤ max x 0:=le_max_right _ _;positivity)
lemma supportFactor_zero (n:ℕ):supportFactor n 0=0:=by simp [supportFactor]
lemma supportFactor_nonneg (n:ℕ)(t:ℝ):0≤supportFactor n t:=by
  unfold supportFactor;have h:0≤ max t 0:=le_max_right _ _;positivity
lemma supportFactor_le_one (n:ℕ)(t:ℝ):supportFactor n t≤1:=by
  unfold supportFactor
  have h:0≤ max t 0:=le_max_right _ _
  apply (div_le_one (by positivity)).mpr
  exact le_add_of_nonneg_right (by positivity)

/-- Quantitative small spectral moment for p∈(0,2], uniformly on all
genuine bounded operators with a positive finite-support trace carrier.
The proof uses scalar splitting and regularized positive powers. -/
theorem supportedMoment_small_le (Y Q:OrbitOp (Γ:=Γ) D)
    (hY:Y∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hQ:0≤Q)(hYQ:Y*Q=Y){p η:ℝ}(hp:0<p)(hp2:p≤2)(hη:0<η):
    actualTraceMoment D hD p Y≤
      ENNReal.ofReal (η^(p/2))*localizedTraceWeight D hD Q+
      ENNReal.ofReal (η^(p/2-1))*actualTraceMoment D hD 2 Y := by
  let B:=star Y*Y
  let r:=p/2
  have hr:0<r:=by unfold r;linarith
  have hr1:r≤1:=by unfold r;linarith
  have hB:0≤B:=star_mul_self_nonneg Y
  have hBm:B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ (tensorVN_star_mem_general D hD Y hY) hY
  let R(n:ℕ):=cfc (fun t:ℝ=>t*cycleRegularizer r n t) B
  let U(n:ℕ):=cfc (supportFactor n) B
  have hpU(n:ℕ):0≤U n:=cfc_nonneg (fun t _=>supportFactor_nonneg n t)
  have hU(n:ℕ):U n≤Q:=by
    have he:=actual_cfc_support_bound B Q hB hQ (supported_square_eq D Y Q hQ hYQ)
      (supportFactor n) (supportFactor_cont n) (supportFactor_zero n) (C:=1)
      (fun t _=>supportFactor_le_one n t)
    simpa only [Complex.ofReal_one,one_smul] using he
  have hR(n:ℕ):R n≤((η^r:ℝ):ℂ)•U n+((η^(r-1):ℝ):ℂ)•B := by
    have he:cfc (fun t:ℝ=>η^r*supportFactor n t+η^(r-1)*t) B=
        ((η^r:ℝ):ℂ)•U n+((η^(r-1):ℝ):ℂ)•B := by
      rw [cfc_add B (fun t:ℝ=>η^r*supportFactor n t) (fun t:ℝ=>η^(r-1)*t) (continuous_const.mul (supportFactor_cont n)).continuousOn
        (continuous_const.mul continuous_id).continuousOn,
        cfc_const_mul _ _ _ (supportFactor_cont n).continuousOn,
        cfc_const_mul_id _ B (IsSelfAdjoint.of_nonneg hB)]
      rfl
    rw [←he]
    apply (cfc_le_iff _ _ B (continuous_id.mul (cycleRegularizer_continuous hr n)).continuousOn
      ((continuous_const.mul (supportFactor_cont n)).add (continuous_const.mul continuous_id)).continuousOn
      (IsSelfAdjoint.of_nonneg hB)).mpr
    intro t ht
    have ht0:=spectrum_nonneg_of_nonneg hB ht
    have hEq:t*cycleRegularizer r n t=t^r*supportFactor n t:=by
      unfold cycleRegularizer supportFactor
      rw [max_eq_left ht0]
      ring
    change t*cycleRegularizer r n t≤η^r*supportFactor n t+η^(r-1)*t
    rw [hEq]
    by_cases htη:t≤η
    · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0 htη hr.le) (supportFactor_nonneg n t)).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hη.le _) ht0))
    · have hRpow:t^r≤η^(r-1)*t:=by
        have htpos:0<t:=hη.trans (lt_of_not_ge htη)
        calc
          t^r=t^(r-1)*t := by
            calc
              _=t^((r-1)+1):=by ring_nf
              _=t^(r-1)*t:=by rw [Real.rpow_add htpos,Real.rpow_one]
          _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hη (le_of_lt (lt_of_not_ge htη)) (sub_nonpos.mpr hr1)) ht0
      exact ((mul_le_of_le_one_right (Real.rpow_nonneg ht0 _) (supportFactor_le_one n t)).trans hRpow).trans
        (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hη.le _) (supportFactor_nonneg n t)))
  have hB2:actualTraceMoment D hD 2 Y=localizedTraceWeight D hD B:=by
    unfold actualTraceMoment
    rw [show (2:ℝ)/2=1 by norm_num]
    simp_rw [Real.rpow_one]
    rw [cfc_id' ℝ B (IsSelfAdjoint.of_nonneg hB)]
  have hTr(n:ℕ):localizedTraceWeight D hD (R n)≤
      ENNReal.ofReal (η^r)*localizedTraceWeight D hD Q+ENNReal.ofReal (η^(r-1))*localizedTraceWeight D hD B := by
    have hUmem:U n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      tensor_cfc_mem_of_bicommutant _ B hBm (IsSelfAdjoint.of_nonneg hB) _ (supportFactor_cont n)
    have hu:((η^r:ℝ):ℂ)•U n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      trueOrbitVN_smul D hD _ hUmem _
    have hb:((η^(r-1):ℝ):ℂ)•B∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      trueOrbitVN_smul D hD _ hBm _
    apply (actual_trace_mono_order D hD _ _ (hR n)).trans
    rw [localizedTraceWeight_add D hD _ _ hu hb]
    · rw [actual_real_smul_trace D hD _ (Real.rpow_nonneg hη.le _) _,
        actual_real_smul_trace D hD _ (Real.rpow_nonneg hη.le _) _]
      exact add_le_add (mul_le_mul_left' (actual_trace_mono_order D hD _ _ (hU n)) _) le_rfl
    · intro v
      rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
      exact mul_nonneg (Real.rpow_nonneg hη.le _) (actual_positive_quad _ (hpU n) _)
    · intro v
      rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
      exact mul_nonneg (Real.rpow_nonneg hη.le _) (actual_positive_quad _ hB _)
  have hlim:=cycleRegularized_cfc_tendsto B hB hr
  have hl:localizedTraceWeight D hD (cfc (fun t:ℝ=>t^r) B)≤⨆n,localizedTraceWeight D hD (R n) :=
    localizedTraceWeight_le_iSup_strong atTop D hD _ _ (fun v=>
      ((ContinuousLinearMap.apply ℂ (orbitHilbert (Γ:=Γ) D) v).continuous.continuousAt.tendsto.comp hlim))
  rw [hB2]
  exact hl.trans (iSup_le hTr)

/-- Large spectral moments are controlled by the actual operator norm
and the trace-square, with no support assumption. -/
theorem largeMoment_le_square (Y:OrbitOp (Γ:=Γ) D){p M:ℝ}(hp:2≤p)(hM:‖Y‖≤M):
    actualTraceMoment D hD p Y≤ENNReal.ofReal ((M^2+1)^(p/2-1))*actualTraceMoment D hD 2 Y := by
  let B:=star Y*Y
  let r:=p/2
  have hr:0<r:=by unfold r;linarith
  have hB:0≤B:=star_mul_self_nonneg Y
  have hM0:0≤M:=(norm_nonneg _).trans hM
  have hN:‖B‖≤M^2:=by
    unfold B
    have he:‖star Y‖=‖Y‖:=ContinuousLinearMap.adjoint.norm_map _
    exact (norm_mul_le _ _).trans (by rw [he,pow_two];exact mul_le_mul hM hM (norm_nonneg _) hM0)
  have he:cfc (fun t:ℝ=>t^r) B≤(((M^2+1)^(r-1):ℝ):ℂ)•B := by
    have hs:cfc (fun t:ℝ=>(M^2+1)^(r-1)*t) B=((M^2+1)^(r-1):ℝ)•B:=
      cfc_const_mul_id _ B (IsSelfAdjoint.of_nonneg hB)
    change cfc (fun t:ℝ=>(M^2+1)^(r-1)*t) B=(((M^2+1)^(r-1):ℝ):ℂ)•B at hs
    rw [←hs]
    apply (cfc_le_iff _ _ B (Real.continuous_rpow_const hr.le).continuousOn (continuous_const.mul continuous_id).continuousOn
      (IsSelfAdjoint.of_nonneg hB)).mpr
    intro t ht
    have ht0:=spectrum_nonneg_of_nonneg hB ht
    have hn:‖t‖≤‖B‖:=IsometricContinuousFunctionalCalculus.norm_spectrum_le B ht (IsSelfAdjoint.of_nonneg hB)
    rw [Real.norm_eq_abs,abs_of_nonneg ht0] at hn
    have htM:t≤M^2+1:=(hn.trans hN).trans (by linarith)
    by_cases h0:t=0
    · simp [h0,Real.zero_rpow hr.ne']
    · have htpos:0<t:=lt_of_le_of_ne ht0 (Ne.symm h0)
      calc
        t^r=t^(r-1)*t:=by
          calc
            _=t^((r-1)+1):=by ring_nf
            _=_:=by rw [Real.rpow_add htpos,Real.rpow_one]
        _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0 htM (by unfold r;linarith)) ht0
  have hB2:actualTraceMoment D hD 2 Y=localizedTraceWeight D hD B:=by
    unfold actualTraceMoment
    rw [show (2:ℝ)/2=1 by norm_num]
    simp_rw [Real.rpow_one]
    rw [cfc_id' ℝ B (IsSelfAdjoint.of_nonneg hB)]
  rw [hB2]
  exact (actual_trace_mono_order D hD _ _ he).trans_eq
    (actual_real_smul_trace D hD _ (Real.rpow_nonneg (by positivity) _) B)

end
end R407
