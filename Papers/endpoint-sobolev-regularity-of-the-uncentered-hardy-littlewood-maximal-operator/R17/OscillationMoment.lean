import R17.PotentialAssembly
import R17.ActualStrongMax

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def maximalStrongConstant (d:ℕ) (α p:ℝ):ℝ≥0∞ :=
    ENNReal.ofReal ((2*((1+α)^d)*(3:ℝ)^d)*p*(2:ℝ)^(p-1)/(p-1))

theorem actual_maximal_LpNorm {f:X d→ℝ} (hf:Measurable f)
    (hfi:Integrable f volume) (hfn:∀x,0≤f x) {α p:ℝ} (hα:0≤α) (hp:1<p):
    realMomentNorm volume p (maxReal α f)≤
      (maximalStrongConstant d α p)^(1/p)*realMomentNorm volume p f := by
  have hp0:0<p:=(by norm_num:(0:ℝ)<1).trans hp
  unfold realMomentNorm maximalStrongConstant
  have hm0:∀x,0≤ maxReal α f x:=fun _=>ENNReal.toReal_nonneg
  simp_rw [abs_of_nonneg (hfn _),abs_of_nonneg (hm0 _)]
  have h:=ENNReal.rpow_le_rpow (actual_maximal_strong_rpow hf hfi hfn hα hp) (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity)] at h
  exact h

lemma localHolder_norm {Q:Set (X d)} {f:X d→ℝ} (hf:Measurable f) (hfn:∀x,0≤f x)
    {p:ℝ} (hp:1<p):
    (∫⁻ x in Q,ENNReal.ofReal (f x) ∂volume)≤
      volume Q^((p-1)/p)*realMomentNorm (volume.restrict Q) p f := by
  have hp0:0<p:=(by norm_num:(0:ℝ)<1).trans hp
  have h:=finite_measure_moment_holder (volume.restrict Q) hf.ennreal_ofReal.aemeasurable hp
  rw [Measure.restrict_apply_univ] at h
  have H:=ENNReal.rpow_le_rpow h (show 0≤1/p by positivity)
  rw [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),←ENNReal.rpow_mul,
    show (p-1)*(1/p)=(p-1)/p by ring] at H
  unfold realMomentNorm
  simp_rw [abs_of_nonneg (hfn _),←ENNReal.ofReal_rpow_of_nonneg (hfn _) hp0.le]
  exact H

/-- Local oscillation budget from the actual positive aperture maximal
operator. v need only be a true pointwise oscillation envelope on Q;
the right side keeps the actual finite-volume Holder factor. -/
theorem maximal_local_oscillation_bound {Q:Set (X d)} (hQ:MeasurableSet Q)
    {f v:X d→ℝ} (hf:Measurable f) (hfi:Integrable f volume) (hfn:∀x,0≤f x)
    {α p A:ℝ} (hα:0≤α) (hp:1<p) (hA:0≤A)
    (hv:∀x∈Q,v x≤A*maxReal α f x) :
    (∫⁻ x in Q,ENNReal.ofReal (v x) ∂volume)≤
      ENNReal.ofReal A*volume Q^((p-1)/p)*(maximalStrongConstant d α p)^(1/p)*realMomentNorm volume p f := by
  have hm:Measurable (maxReal α f):=(R136.posMax_measurable hα _).ennreal_toReal
  have H := lintegral_mono_ae (((ae_restrict_iff' hQ).mpr
    (Eventually.of_forall fun x hx=>(ENNReal.ofReal_le_ofReal (hv x hx)).trans_eq
      (ENNReal.ofReal_mul hA))):∀ᵐ x∂(volume:Measure (X d)).restrict Q,
        ENNReal.ofReal (v x)≤ENNReal.ofReal A*ENNReal.ofReal (maxReal α f x))
  rw [lintegral_const_mul _ hm.ennreal_ofReal] at H
  have H1:=localHolder_norm hm (fun _=>ENNReal.toReal_nonneg) (Q:=Q) hp
  have H2:realMomentNorm (volume.restrict Q) p (maxReal α f)≤realMomentNorm volume p (maxReal α f):=
    ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl))
      (show 0≤1/p from div_nonneg zero_le_one (by linarith))
  have H3:=actual_maximal_LpNorm hf hfi hfn hα hp
  refine H.trans (mul_le_mul_left' (H1.trans (mul_le_mul_left' (H2.trans H3) _)) _ |>.trans_eq ?_)
  ac_rfl

lemma indicator_abs_norm_eq {U:Set (X d)} (hU:MeasurableSet U) (g:X d→ℝ) (c:ℝ)
    {p:ℝ} (hp:0<p):
    realMomentNorm volume p (U.indicator (fun y=>|g y-c|))=
      realMomentNorm (volume.restrict U) p (fun y=>g y-c) := by
  unfold realMomentNorm
  congr 1
  rw [←lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases hx:x∈U
  · rw [indicator_of_mem hx,indicator_of_mem hx,abs_abs]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,abs_zero,Real.zero_rpow hp.ne',ENNReal.ofReal_zero]

/-- Localized maximal oscillation sends the exact potential norm
estimate directly into the source's L1 oscillation budget. -/
theorem potential_to_maximal_oscillation {Q U:Set (X d)} (hQ:MeasurableSet Q) (hU:MeasurableSet U)
    {g v:X d→ℝ} (hg:Measurable g) (c:ℝ)
    (hI:Integrable (U.indicator (fun x=>|g x-c|)) volume)
    {α p A:ℝ} (hα:0≤α) (hp:1<p) (hA:0≤A)
    (hv:∀x∈Q,v x≤A*maxReal α (U.indicator (fun y=>|g y-c|)) x)
    (E:ℝ≥0∞) (hE:realMomentNorm (volume.restrict U) p (fun x=>g x-c)≤E) :
    (∫⁻ x in Q,ENNReal.ofReal (v x) ∂volume)≤
      ENNReal.ofReal A*volume Q^((p-1)/p)*(maximalStrongConstant d α p)^(1/p)*E := by
  have H:=maximal_local_oscillation_bound hQ ((hg.sub measurable_const).abs.indicator hU) hI
    (fun x=>indicator_nonneg (fun _ _=>abs_nonneg _) x) hα hp hA hv
  rw [indicator_abs_norm_eq hU g c (by linarith:0<p)] at H
  exact H.trans (mul_le_mul_left' hE _)

end
end R17
