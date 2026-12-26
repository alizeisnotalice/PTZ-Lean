import Directional.ActualPositiveMollifier
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace Convolution ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}

lemma clip_real_compact (f:EVec d→ℝ≥0∞)(n:ℕ):HasCompactSupport (fun x=>(clip f n x).toReal):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:EVec d) (n:ℝ))
  intro x hx
  by_contra h
  have he:¬‖x‖≤(n:ℝ):=by simpa [mem_closedBall,dist_zero_right] using h
  exact hx (by simp [clip,he])
lemma clip_real_nonneg (f:EVec d→ℝ≥0∞)(n:ℕ)(x:EVec d):0≤(clip f n x).toReal:=ENNReal.toReal_nonneg
lemma clip_real_le (f:EVec d→ℝ≥0∞)(n:ℕ)(x:EVec d):(clip f n x).toReal≤(n:ℝ):=by
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (clip_bound f n x)
lemma clip_real_exact (f:EVec d→ℝ≥0∞)(n:ℕ)(x:EVec d):
    ENNReal.ofReal ((clip f n x).toReal)=clip f n x:=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (clip_bound f n x))

/-- Remove every smoothness, positivity-regularization and finite-support
restriction from a nonnegative Schwartz energy estimate. The extension
uses actual normalized bump convolutions (exact Lp contraction), a.e.
differentiation, monotone clipping, and true countable parallel-line
representative invariance. -/
theorem actual_strong_line_of_nonnegative_schwartz (S:Set (EVec d))(hS:S.Countable)
    {p C:ℝ}(hp:1<p)
    (h:∀ f:SchwartzMap (EVec d) ℝ,(∀ x,0≤f x)→
      (∫⁻ x,lineMax S (fun y=>ENNReal.ofReal (f y)) x^p)≤
        ENNReal.ofReal (C^p)*(∫⁻ x,ENNReal.ofReal (f x)^p)):
    StrongEnergy (lineMax S) volume p C:=by
  classical
  intro f hf hfE
  let g:=hf.mk f
  have hg:Measurable g:=hf.measurable_mk
  have hfg:lineMax S f=ᵐ[volume]lineMax S g:=
    actual_countable_axis_ae_invariant volume hS hf.ae_eq_mk
  refine ⟨(actual_lineMax_countable_measurable S hS hg).aemeasurable.congr hfg.symm,?_⟩
  have hE1:(∫⁻ x,lineMax S f x^p)=(∫⁻ x,lineMax S g x^p):=lintegral_congr_ae (hfg.fun_comp (fun t=>t^p))
  have hE2:(∫⁻ x,f x^p)=(∫⁻ x,g x^p):=lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun t=>t^p))
  rw [hE1,hE2]
  have hp0:0<p:=by linarith
  let B:=ENNReal.ofReal (C^p)*(∫⁻ x,g x^p)
  have hClip:∀ n,(∫⁻ x,lineMax S (clip g n) x^p)≤B:=by
    intro n
    let b:EVec d→ℝ:=fun x=>(clip g n x).toReal
    have hb:Measurable b:=(clip_measurable hg n).ennreal_toReal
    have hb0:∀ x,0≤b x:=clip_real_nonneg g n
    have hbLe:∀ x,b x≤(n:ℝ):=clip_real_le g n
    have hbNorm:∀ x,‖b x‖≤(n:ℝ):=fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hb0 x)];exact hbLe x
    have hbLoc:=positiveMollified_locallyIntegrable b hb hbNorm
    have hbComp:HasCompactSupport b:=clip_real_compact g n
    let F:ℕ→EVec d→ℝ≥0∞:=fun j x=>ENNReal.ofReal (positiveMollified b j x)
    let G:ℕ→SchwartzMap (EVec d) ℝ:=fun j=>realCompactSchwartz (positiveMollified b j)
      (positiveMollified_smooth b hbLoc j) (positiveMollified_compact b hbComp j)
    have hGF:∀ j x,ENNReal.ofReal (G j x)=F j x:=fun _ _=>rfl
    have hGn:∀ j x,0≤G j x:=fun j x=>positiveMollified_nonneg b hb0 j x
    have hF:∀ j,Measurable (F j):=fun j=>(positiveMollified_smooth b hbLoc j).continuous.measurable.ennreal_ofReal
    have hLim:∀ᵐ x∂volume,Tendsto (fun j=>F j x) atTop (𝓝 (clip g n x)):=by
      filter_upwards [positiveMollified_ae_tendsto b hbLoc] with x hx
      have hB:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
      change Tendsto (fun j=>F j x) atTop (𝓝 (ENNReal.ofReal (b x))) at hB
      rwa [clip_real_exact g n x] at hB
    apply actual_lineMax_fatou_bound S hS F (clip g n) hF (clip_measurable hg n).aemeasurable hLim hp0 B
    intro j
    have hJ:=h (G j) (hGn j)
    have hEq:(fun y=>ENNReal.ofReal (G j y))=F j:=funext (hGF j)
    rw [hEq] at hJ
    change (∫⁻ x,lineMax S (F j) x^p)≤ENNReal.ofReal (C^p)*(∫⁻ x,F j x^p) at hJ
    have hE:∫⁻ x,F j x^p≤∫⁻ x,ENNReal.ofReal (b x)^p:=
      positiveMollified_energy b hb hb0 hbLe (by positivity) hp.le j
    have hEb:(fun x=>ENNReal.ofReal (b x)^p)=(fun x=>clip g n x^p):=funext (fun x=>congrArg (fun t:ℝ≥0∞=>t^p) (clip_real_exact g n x))
    rw [hEb] at hE
    exact hJ.trans (mul_le_mul_left' (hE.trans (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (clip_le g n x) hp0.le))) _)
  have hEq:(fun x=>lineMax S g x^p)=(fun x=>⨆ n,lineMax S (clip g n) x^p):=by
    funext x
    have he:g=(fun y=>⨆ n,clip g n y):=funext (fun y=>(clip_iSup g y).symm)
    conv_lhs=>rw [he]
    rw [actual_lineMax_iSup_monotone S _ (clip_measurable hg) (clip_mono g),ennreal_rpow_isup _ hp0]
  rw [hEq]
  have hm:∀ n,Measurable (fun x=>lineMax S (clip g n) x^p):=fun n=>
    ENNReal.continuous_rpow_const.measurable.comp
      (actual_lineMax_countable_measurable S hS (clip_measurable hg n))
  have hmono:Monotone (fun n x=>lineMax S (clip g n) x^p):=fun n m hnm x=>
    ENNReal.rpow_le_rpow (actual_lineMax_input_mono S (fun y=>clip_mono g hnm y) x) hp0.le
  rw [lintegral_iSup hm hmono]
  exact iSup_le hClip
end
end Directional
