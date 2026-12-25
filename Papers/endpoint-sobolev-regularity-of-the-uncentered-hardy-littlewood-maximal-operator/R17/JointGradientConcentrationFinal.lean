import R17.JointFineConcentration
import R17.ActualTailGradientEstimate
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {d:ℕ}[Nonempty (Fin d)] {a A:ℝ}(P:JointConcentrationData (d:=d) a A)

lemma finite_measure_tail_tendsto (μ:Measure (X d))[IsFiniteMeasure μ]:
    Tendsto (fun n:ℕ=>μ {x| (n:ℝ)<‖x‖}) atTop (𝓝 0):=by
  let E:=fun n:ℕ=>{x:X d|(n:ℝ)<‖x‖}
  have hE:Antitone E:=by
    intro m n hmn x hx
    change (m:ℝ)<‖x‖
    exact lt_of_le_of_lt (by exact_mod_cast hmn: (m:ℝ)≤(n:ℝ)) hx
  have hM:∀n,MeasurableSet (E n):=fun n=>measurableSet_lt measurable_const continuous_norm.measurable
  have hInter:(⋂n,E n)=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n,hn⟩:=exists_nat_gt ‖x‖
    exact (not_lt_of_gt hn) (mem_iInter.mp hx n)
  have hT:=tendsto_measure_iInter_atTop (μ:=μ) (fun n=>(hM n).nullMeasurableSet) hE ⟨0,measure_ne_top _ _⟩
  rwa [hInter,measure_empty] at hT

lemma JointConcentrationData.input_integral_uniform:
    ∃M:ℝ,0≤M ∧∀j,(∫x,P.gj j x)≤M:=by
  obtain ⟨B,hB⟩:=P.hgT.bddAbove_range
  let M:=max B 0+(∫x,P.g x)
  refine ⟨M,add_nonneg (le_max_right _ _) (integral_nonneg P.hN),?_⟩
  intro j
  have H:(∫x,P.gj j x)≤∫x,|P.gj j x-P.g x|+P.g x:=by
    apply integral_mono (P.hgj j) (((P.hgj j).sub P.hg).abs.add P.hg)
    intro x
    change P.gj j x≤|P.gj j x-P.g x|+P.g x
    linarith [le_abs_self (P.gj j x-P.g x)]
  have he:(∫x,|P.gj j x-P.g x|+P.g x)=(∫x,|P.gj j x-P.g x|)+(∫x,P.g x):=
    integral_add ((P.hgj j).sub P.hg).abs P.hg
  rw [he] at H
  exact H.trans (add_le_add_right ((hB (mem_range_self j)).trans (le_max_left _ _)) _)

lemma JointConcentrationData.errorMass_le_outputs(j:ℕ):
    P.errorMass j≤P.outputMassj j+P.outputPolar.mass:=by
  change volume.withDensity (fun x=>ENNReal.ofReal ‖P.Hj j x-P.H x‖)≤
    volume.withDensity (fun x=>ENNReal.ofReal ‖P.Hj j x‖)+volume.withDensity (fun x=>ENNReal.ofReal ‖P.H x‖)
  rw [←withDensity_add_left ((P.hmHj j).norm.ennreal_ofReal)]
  apply withDensity_mono
  apply Eventually.of_forall
  intro x
  change ENNReal.ofReal ‖P.Hj j x-P.H x‖≤ENNReal.ofReal ‖P.Hj j x‖+ENNReal.ofReal ‖P.H x‖
  rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)

/-- Genuine joint strong L1 gradient convergence from actual a.e.
convergence: local Whitney concentration plus the true optimal-radius
tail estimate yields full-space convergence, all apertures in [a,A]. -/
theorem JointConcentrationData.actual_gradient_L1 (hd:2≤d)(ha:0<a)(hA:a≤A):
    Tendsto (fun j=>∫x,‖P.Hj j x-P.H x‖ ∂volume) atTop (𝓝 0):=by
  letI:=P.inputMass_finite
  letI:IsFiniteMeasure P.outputPolar.mass:=⟨P.outputPolar.finite⟩
  obtain ⟨D,hD,HD⟩:=P.compact_budget hd ha hA
  have hLocal:=deterministic_local_concentration P.inputMass P.inputMass_ac P.errorMass hD.le HD (P.fine_budget hd ha hA)
  obtain ⟨C,hC,HC⟩:=actual_tail_gradient_estimate hd a A ha hA
  obtain ⟨M,hM,hMt⟩:=P.input_integral_uniform
  have hGlobal:Tendsto (fun j=>P.errorMass j univ) atTop (𝓝 0):=by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    by_cases hTop:ε=⊤
    · exact Eventually.of_forall fun j=>hTop ▸ le_top
    let η:ℝ:=ε.toReal/(8*(C+1))
    have hεR:0<ε.toReal:=ENNReal.toReal_pos hε.ne' hTop
    have hη:0<η:=by unfold η;positivity
    obtain ⟨n,hn1,hn2⟩:=(((ENNReal.tendsto_nhds_zero.mp (finite_measure_tail_tendsto P.inputMass)) _
        (ENNReal.ofReal_pos.mpr hη)).and
      ((ENNReal.tendsto_nhds_zero.mp (finite_measure_tail_tendsto P.outputPolar.mass)) _
        (ENNReal.ofReal_pos.mpr hη))).exists
    let R:ℝ:=2*((n:ℝ)+1)+M/η+1
    have hR:0<R:=by unfold R;positivity
    have hnR:(n:ℝ)≤R/2:=by unfold R;linarith [div_nonneg hM hη.le]
    have hMR:M/R≤η:=by
      apply (div_le_iff₀ hR).mpr
      have h:(M/η)*η=M:=div_mul_cancel₀ _ hη.ne'
      unfold R
      nlinarith [mul_nonneg hη.le (show 0≤(n:ℝ) by positivity)]
    let K:=closedBall (0:X d) R
    let E:Set (X d):={x|R<‖x‖}
    have hK:IsCompact K:=isCompact_closedBall _ _
    have hE:MeasurableSet E:=measurableSet_lt measurable_const continuous_norm.measurable
    have hCov:K∪E=univ:=by
      ext x
      simp only [mem_union,mem_univ,iff_true,K,E,mem_closedBall,dist_zero_right,mem_setOf_eq]
      exact le_or_gt _ _
    have hTele:=ENNReal.tendsto_nhds_zero.mp (hLocal K hK) (ENNReal.ofReal (ε.toReal/2))
      (ENNReal.ofReal_pos.mpr (by positivity))
    filter_upwards [hTele,P.inputMass_stable η hη] with j hj hSt
    have hInput:P.inputMassj j {x|R/2<‖x‖}≤ENNReal.ofReal η+ENNReal.ofReal η:=
      (hSt _).trans (add_le_add_right ((measure_mono (fun x hx=>hnR.trans_lt hx)).trans hn1) _)
    have hOut:P.outputMassj j E≤ENNReal.ofReal C*(ENNReal.ofReal η+(ENNReal.ofReal η+ENNReal.ofReal η)):=by
      have H:=HC (P.αj j) (P.haj j) (P.hAj j) (P.gj j) (P.hgj j) (P.hNj j) (P.inputPolarj j)
        (P.Hj j) (P.hmHj j) (P.outputPolarj j) (P.hUlocj j)
        (fun S hS=>P.outputMassj_apply j hS) (P.actual_selection ha j) R hR
      exact H.trans (mul_le_mul_left' (add_le_add (ENNReal.ofReal_le_ofReal
        ((div_le_div_of_nonneg_right (hMt j) hR.le).trans hMR)) hInput) _)
    have hOld:P.outputPolar.mass E≤ENNReal.ofReal η:=
      (measure_mono (fun x hx=>hnR.trans_lt (lt_of_le_of_lt (by linarith:R/2≤R) hx))).trans hn2
    have hErr:P.errorMass j E≤ENNReal.ofReal C*(ENNReal.ofReal η+(ENNReal.ofReal η+ENNReal.ofReal η))+ENNReal.ofReal η:=
      (P.errorMass_le_outputs j E).trans (by rw [Measure.add_apply];exact add_le_add hOut hOld)
    calc
      _=P.errorMass j (K∪E):=by rw [hCov]
      _≤P.errorMass j K+P.errorMass j E:=measure_union_le K E
      _≤ENNReal.ofReal (ε.toReal/2)+(ENNReal.ofReal C*(ENNReal.ofReal η+(ENNReal.ofReal η+ENNReal.ofReal η))+ENNReal.ofReal η):=add_le_add hj hErr
      _≤ENNReal.ofReal ε.toReal:=by
        rw [←ENNReal.ofReal_add hη.le hη.le,←ENNReal.ofReal_add hη.le (by positivity),
          ←ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_add (by positivity) hη.le,←ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hh:η*(8*(C+1))=ε.toReal:=by unfold η;field_simp
        nlinarith [mul_nonneg hC.le hη.le]
      _=ε:=ENNReal.ofReal_toReal hTop
  have hT:=ENNReal.continuousAt_toReal (by simp:(0:ℝ≥0∞)≠⊤) |>.tendsto.comp hGlobal
  have hEq(j:ℕ):(P.errorMass j univ).toReal=∫x,‖P.Hj j x-P.H x‖:=by
    have hI:Integrable (fun x=>‖P.Hj j x-P.H x‖) volume:=((P.hHj j).1.sub P.hH.1).norm
    rw [P.errorMass_apply j MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>norm_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
  simpa only [Function.comp_def,hEq,ENNReal.toReal_zero] using hT
end
end R17
