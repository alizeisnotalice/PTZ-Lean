import R17.JointFineHelpers
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2700000
variable {d:ℕ}[Nonempty (Fin d)] {a A:ℝ}(P:JointConcentrationData (d:=d) a A)

/-- Local mass concentration vanishes at input-variation almost every
point: use actual Lebesgue differentiation and a persistent strict
detachment sample, then the actual Whitney charge and weak estimate. -/
theorem JointConcentrationData.fine_budget (hd:2≤d)(ha:0<a)(hA:a≤A):
    ∀ᵐx∂P.inputMass,∀ε:ℝ,0<ε→∀δ:ℝ,0<δ→∃r:ℝ,0<r∧r<δ∧
      ∀ᶠj:ℕ in atTop,P.errorMass j (closedBall x r)≤ENNReal.ofReal ε*volume (closedBall x r):=by
  obtain ⟨C,hC,L,hL,HC⟩:=actual_whitney_strict_gap_charge_ae hd a A ha hA
  have hAp:0<A:=ha.trans_le hA
  filter_upwards [P.input_strict_ae ha,P.inputMass_ac.ae_le (actualStrongApprox_lebesgue_ae P.hg.locallyIntegrable),
    P.inputMass_ac.ae_le (actualStrongApprox_lebesgue_ae P.hF.1.norm.locallyIntegrable)] with x hStrict hLg hLF
  intro ε hε δ hδ
  obtain ⟨θ,ρ,hθ,hρ,hGap⟩:=P.strict_gap_neighborhood ha x hLg hStrict
  let D:ℝ:=((3:ℝ)^d*(L+A+2)^d)/θ
  have hD:0<D:=by unfold D;positivity
  let κ:ℝ:=min (1/4) (ε/(8*(C+1)*(‖P.F x‖+2)))
  have hκ:0<κ:=by unfold κ;positivity
  have hκ1:κ<1:=(min_le_left _ _).trans_lt (by norm_num)
  have hκBudget:C*(‖P.F x‖*κ+2*κ)≤ε/2:=by
    have H:κ*(8*(C+1)*(‖P.F x‖+2))≤ε:=(le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have H':0≤κ*(‖P.F x‖+2):=by positivity
    nlinarith [mul_nonneg (show 0≤κ by positivity) (show 0≤‖P.F x‖+2 by positivity)]
  let ζ:ℝ:=κ/(2*(D+1))
  have hζ:0<ζ:=by unfold ζ;positivity
  have hDζ:D*(2*ζ)≤κ:=by
    unfold ζ
    have H:0<D+1:=by positivity
    have he:2*(κ/(2*(D+1)))=κ/(D+1):=by field_simp <;> ring
    rw [he,mul_div]
    apply (div_le_iff₀ H).mpr
    nlinarith
  have hgSmall:=local_cube_error_small P.hg.locallyIntegrable x hLg hζ
  have hFSmall:=local_cube_error_small P.hF.1.norm.locallyIntegrable x hLF hκ
  have hRsmall:Ioo (0:ℝ) (min ρ δ)∈𝓝[>] 0:=by
    rw [show Ioo (0:ℝ) (min ρ δ)=Iio (min ρ δ)∩Ioi 0 by ext y; simp [and_comm]]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hρ hδ))) self_mem_nhdsWithin
  obtain ⟨R,hgR,hFR,hR⟩:=(hgSmall.and (hFSmall.and hRsmall)).exists
  have hR0:0<R:=hR.1
  have hRρ:R<ρ:=hR.2.trans_le (min_le_left _ _)
  have hRδ:R<δ:=hR.2.trans_le (min_le_right _ _)
  let B:=closedBall x (R/2)
  let Q:=openCube x R
  let V:=volume B
  let v:=V.toReal
  have hV0:0<V:=by unfold V B;rw [Measure.addHaar_closedBall_eq_addHaar_ball];exact measure_ball_pos volume _ (by positivity)
  have hVt:V≠⊤:=measure_closedBall_lt_top.ne
  have hv:0<v:=ENNReal.toReal_pos hV0.ne' hVt
  have hvEq:ENNReal.ofReal v=V:=ENNReal.ofReal_toReal hVt
  have hQ:MeasurableSet Q:=openCube_measurable _ _
  have hBsub:B⊆Q:=closedBall_half_subset_openCube x hR0
  have hVolLe:V≤volume (ball (0:X d) R):=by
    unfold V B
    rw [Measure.addHaar_closedBall_eq_addHaar_ball,volume_ball_scale x (by positivity:0<R/2),←volume_ball_scale (0:X d) (by positivity:0<R/2)]
    exact measure_mono (ball_subset_ball (by linarith))
  obtain ⟨k,hk⟩:=(R136.dyadicRadius_tends.eventually (Iio_mem_nhds (show 0<R/(1+A) by positivity))).exists
  let t:=R136.dyadicRadius k
  have ht:0<t:=R136.dyadicRadius_pos k
  have htR:(1+A)*t≤R:=by rw [mul_comm];exact ((lt_div_iff₀ (by positivity:0<1+A)).mp hk).le
  refine ⟨R/2,by positivity,by linarith,?_⟩
  filter_upwards [hGap R hR0 hRρ,
    P.hgT.eventually (Iio_mem_nhds (show 0<ζ*v by positivity)),
    P.inputMass_stable (κ*v) (by positivity),
    P.error_split_eventually ha k (closedCube x R) (closedCube_isCompact x hR0.le) (η:=ε*v/2) (by positivity)] with j hGapj hgj hSt hSplit
  let O:=whitneyExceptional (P.gj j) x R (P.g x) θ L A
  have hO:IsOpen O:=whitneyExceptional_open _ _ _ _ _ _ _
  have hjLocal:(∫y in openCube x (3*R),|P.gj j y-P.g x|)≤2*ζ*v:=by
    have hI:=localIntegrable_cube (datum_sub_const_locallyIntegrable (P.hgj j).locallyIntegrable (P.g x)) x (3*R)
    have hJ:=localIntegrable_cube (datum_sub_const_locallyIntegrable P.hg.locallyIntegrable (P.g x)) x (3*R)
    have hIJ:Integrable (fun y=>|P.gj j y-P.g y|) volume:=((P.hgj j).sub P.hg).abs
    have HH:(∫y in openCube x (3*R),|P.gj j y-P.g x|)≤
        ∫y in openCube x (3*R),|P.gj j y-P.g y|+|P.g y-P.g x|:=by
      apply integral_mono hI.abs (hIJ.integrableOn.add hJ.abs)
      intro y
      have H:=abs_add_le (P.gj j y-P.g y) (P.g y-P.g x)
      rwa [sub_add_sub_cancel] at H
    have he:(∫y in openCube x (3*R),|P.gj j y-P.g y|+|P.g y-P.g x|)=
        (∫y in openCube x (3*R),|P.gj j y-P.g y|)+(∫y in openCube x (3*R),|P.g y-P.g x|):=
      integral_add hIJ.integrableOn hJ.abs
    rw [he] at HH
    have hq: (∫y in openCube x (3*R),|P.gj j y-P.g y|)≤∫y,|P.gj j y-P.g y|:=
      setIntegral_le_integral hIJ (Eventually.of_forall fun _=>abs_nonneg _)
    change (∫y in openCube x (3*R),|P.g y-P.g x|)≤ζ*v at hgR
    linarith
  have hOV:volume O≤ENNReal.ofReal κ*V:=by
    have HH:=whitneyExceptional_volume_bound (P.hgj j).locallyIntegrable x R (P.g x) hθ hL hAp.le
    change volume O≤ENNReal.ofReal D*ENNReal.ofReal _ at HH
    calc
      _≤ENNReal.ofReal D*ENNReal.ofReal _:=HH
      _≤ENNReal.ofReal D*ENNReal.ofReal (2*ζ*v):=mul_le_mul_left' (ENNReal.ofReal_le_ofReal hjLocal) _
      _≤ENNReal.ofReal κ*V:=by
        rw [←hvEq,←ENNReal.ofReal_mul hD.le,←ENNReal.ofReal_mul hκ.le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right hDζ hv.le])
  have hOVstrict:volume O<volume (ball (0:X d) R):=by
    apply lt_of_lt_of_le (hOV.trans_lt ?_) hVolLe
    have H:ENNReal.ofReal κ*V<(1:ℝ≥0∞)*V:=(ENNReal.mul_lt_mul_right hV0.ne' hVt).mpr (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(1:ℝ))).mpr hκ1)
    simpa using H
  let E:=O∩openCube x (3*R)
  have hE:MeasurableSet E:=hO.measurableSet.inter (openCube_measurable _ _)
  have hInput:P.inputMass E≤ENNReal.ofReal (‖P.F x‖*κ*v+κ*v):=by
    rw [P.inputMass_apply hE]
    have hP:∀y,ENNReal.ofReal ‖P.F y‖≤ENNReal.ofReal ‖P.F x‖+ENNReal.ofReal |‖P.F y‖-‖P.F x‖|:=by
      intro y
      rw [←ENNReal.ofReal_add (norm_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (‖P.F y‖-‖P.F x‖)])
    have hInt:IntegrableOn (fun y=>|‖P.F y‖-‖P.F x‖|) (openCube x (3*R)) volume:=
      (localIntegrable_cube (datum_sub_const_locallyIntegrable P.hF.1.norm.locallyIntegrable _) x _).abs
    have hIntE:IntegrableOn (fun y=>|‖P.F y‖-‖P.F x‖|) E volume:=hInt.mono_set inter_subset_right
    calc
      _≤∫⁻y in E,ENNReal.ofReal ‖P.F x‖+ENNReal.ofReal |‖P.F y‖-‖P.F x‖|:=lintegral_mono hP
      _=ENNReal.ofReal ‖P.F x‖*volume E+ENNReal.ofReal (∫y in E,|‖P.F y‖-‖P.F x‖|):=by
        rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,
          ←ofReal_integral_eq_lintegral_ofReal hIntE (Eventually.of_forall fun _=>abs_nonneg _)]
      _≤ENNReal.ofReal ‖P.F x‖*(ENNReal.ofReal κ*V)+ENNReal.ofReal (κ*v):=by
        have H: (∫y in E,|‖P.F y‖-‖P.F x‖|)≤∫y in openCube x (3*R),|‖P.F y‖-‖P.F x‖|:=
          setIntegral_mono_set hInt (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _ hy=>hy.2)
        exact add_le_add (mul_le_mul_left' ((measure_mono inter_subset_left).trans hOV) _)
          (ENNReal.ofReal_le_ofReal (H.trans hFR))
      _=_:=by
        rw [←hvEq,←mul_assoc,←ENNReal.ofReal_mul (norm_nonneg _),←ENNReal.ofReal_mul (by positivity),
          ←ENNReal.ofReal_add (by positivity) (by positivity)]
  have hInj:P.inputMassj j E≤ENNReal.ofReal (‖P.F x‖*κ*v+2*κ*v):=by
    refine (hSt E).trans ?_
    rw [show ‖P.F x‖*κ*v+2*κ*v=(‖P.F x‖*κ*v+κ*v)+κ*v by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add_right hInput _
  have hW:=HC (P.αj j) (P.haj j) (P.hAj j) (P.gj j) (P.hgj j) (P.hNj j)
    (P.inputPolarj j) (P.Hj j) (P.hmHj j) (P.outputPolarj j) (P.hUlocj j)
    (fun S hS=>P.outputMassj_apply j hS) (P.actual_selection ha j) x R hR0 t ht htR
    (P.g x) θ hθ hGapj hOVstrict
  change P.outputMassj j (Q∩P.smallerSet j k)≤ENNReal.ofReal C*P.inputMassj j E at hW
  have hSplitQ:=hSplit Q hQ (openCube_subset_closedCube x R)
  change P.errorMass j B≤ENNReal.ofReal ε*V
  calc
    _≤P.errorMass j Q:=measure_mono hBsub
    _≤P.outputMassj j (Q∩P.smallerSet j k)+ENNReal.ofReal (ε*v/2):=hSplitQ
    _≤ENNReal.ofReal C*P.inputMassj j E+ENNReal.ofReal (ε*v/2):=add_le_add_right hW _
    _≤ENNReal.ofReal C*ENNReal.ofReal (‖P.F x‖*κ*v+2*κ*v)+ENNReal.ofReal (ε*v/2):=
      add_le_add_right (mul_le_mul_left' hInj _) _
    _≤ENNReal.ofReal ε*V:=by
      rw [←hvEq,←ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul hε.le]
      apply ENNReal.ofReal_le_ofReal
      have H:=mul_le_mul_of_nonneg_right hκBudget hv.le
      nlinarith
end
end R17
