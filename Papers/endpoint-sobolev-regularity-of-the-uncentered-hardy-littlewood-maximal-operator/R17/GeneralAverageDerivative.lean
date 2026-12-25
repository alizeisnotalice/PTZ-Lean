import R17.GeneralAverages

namespace R17
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)] {B:ℝ}

def kernelAvgDerivative (κ:GeneralDensity d B) (g:X d→ℝ) (c:X d) (r:ℝ):X d→L[ℝ]ℝ:=
  ∫u,fderiv ℝ g (c+r • u) ∂densityLaw κ

lemma kernelDerivative_integrable (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c:X d) (r:ℝ):
    Integrable (fun u=>fderiv ℝ g (c+r • u)) (densityLaw κ):=by
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  have he:μ.restrict (closedBall (0:X d) 1)=μ:=Measure.restrict_eq_self_of_ae_mem (densityLaw_ae_support κ)
  change Integrable _ μ
  rw [←he]
  exact ((hg.continuous_fderiv (by norm_num)).comp (show Continuous (fun u:X d=>c+r • u) by fun_prop)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

lemma kernelAvgDerivative_apply (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c:X d) (r:ℝ) (v:X d):
    kernelAvgDerivative κ g c r v=∫u,fderiv ℝ g (c+r • u) v ∂densityLaw κ:=by
  rw [kernelAvgDerivative,ContinuousLinearMap.integral_apply (kernelDerivative_integrable κ hg c r)]

/-- Actual Bochner center differentiation for arbitrary measurable
bounded probability densities. No derivative of the density is used. -/
theorem kernelAvg_hasFDerivAt (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (c:X d) (r:ℝ):
    HasFDerivAt (fun x=>kernelAvg κ g x r) (kernelAvgDerivative κ g c r) c:=by
  obtain ⟨C,hC,hbound⟩:=contDiff_derivative_bounded hg hS
  obtain ⟨T,hT⟩:=hS.exists_bound_of_continuous hg.continuous
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  let F:=fun x u:X d=>g (x+r • u)
  let F':=fun x u:X d=>fderiv ℝ g (x+r • u)
  have hder:∀x u,HasFDerivAt (fun z=>F z u) (F' x u) x:=by
    intro x u
    simpa [F,F',ContinuousLinearMap.comp_id] using (hg.differentiable (by norm_num) (x+r • u)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (r • u))
  change HasFDerivAt (fun x=>∫u,F x u ∂μ) (∫u,F' c u ∂μ) c
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ) (F':=F') (ε:=1) (bound:=fun _=>C) one_pos
  · exact Eventually.of_forall fun x=>(hg.continuous.comp (show Continuous (fun u:X d=>x+r • u) by fun_prop)).aestronglyMeasurable
  · exact (integrable_const T).mono' (hg.continuous.comp (show Continuous (fun u:X d=>c+r • u) by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun u=>hT _)
  · exact ((hg.continuous_fderiv (by norm_num)).comp (show Continuous (fun u:X d=>c+r • u) by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun u x _=>hbound _
  · exact integrable_const C
  · exact Eventually.of_forall fun u x _=>hder x u

lemma continuous_kernelAvgDerivative (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (r:ℝ):
    Continuous (fun c=>kernelAvgDerivative κ g c r):=by
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  have he:μ.restrict (closedBall (0:X d) 1)=μ:=Measure.restrict_eq_self_of_ae_mem (densityLaw_ae_support κ)
  unfold kernelAvgDerivative
  change Continuous (fun c:X d=>∫u,fderiv ℝ g (c+r • u) ∂μ)
  rw [←he]
  apply continuous_parametric_integral_of_continuous (μ:=μ)
    (f:=fun c:X d=>fun u:X d=>fderiv ℝ g (c+r • u)) _ (isCompact_closedBall _ _)
  dsimp [Function.uncurry]
  exact (hg.continuous_fderiv (by norm_num)).comp (by fun_prop)

lemma kernelAvgDerivative_bound (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    {C:ℝ} (hC:0≤C) (hb:∀y,‖fderiv ℝ g y‖≤C)
    (c v:X d) (r:ℝ):
    ‖kernelAvgDerivative κ g c r v‖≤C*‖v‖:=by
  let μ:=densityLaw κ
  letI:IsProbabilityMeasure μ:=densityLaw_probability κ
  rw [kernelAvgDerivative_apply κ hg]
  change ‖∫u,fderiv ℝ g (c+r • u) v ∂μ‖≤_
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI:Integrable (fun u=>fderiv ℝ g (c+r • u) v) μ:=(kernelDerivative_integrable κ hg c r).apply_continuousLinearMap v
  have H:=integral_mono hI.norm (integrable_const (C*‖v‖))
    (fun u=>((fderiv ℝ g (c+r • u)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)))
  simpa using H

theorem kernelAvg_move_FTC (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (c v:X d) (r t:ℝ):
    kernelAvg κ g (c+t • v) r-kernelAvg κ g c r=
      intervalIntegral (fun l:ℝ=>kernelAvgDerivative κ g (c+l • v) r v) 0 t volume:=by
  let F:=fun l:ℝ=>kernelAvg κ g (c+l • v) r
  let F':=fun l:ℝ=>kernelAvgDerivative κ g (c+l • v) r v
  have hd:∀l,HasDerivAt F (F' l) l:=by
    intro l
    have hp:HasDerivAt (fun z:ℝ=>c+z • v) v l:=by simpa using ((hasDerivAt_id l).smul_const v).const_add c
    exact (kernelAvg_hasFDerivAt κ hg hS (c+l • v) r).comp_hasDerivAt l hp
  have hc:Continuous F':=((continuous_kernelAvgDerivative κ hg r).comp (by fun_prop)).clm_apply continuous_const
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (hc.intervalIntegrable 0 t)
  simpa [F,F'] using H.symm

def scaledDensity (κ:GeneralDensity d B) (r:ℝ) (z:X d):ℝ:=(r^d)⁻¹*κ.density (r⁻¹ • z)

lemma scaledDensity_measurable (κ:GeneralDensity d B) (r:ℝ):Measurable (scaledDensity κ r):=
  measurable_const.mul (κ.measurable_density.comp (measurable_const.smul measurable_id))

lemma scaledDensity_nonneg (κ:GeneralDensity d B) {r:ℝ} (hr:0<r) (z:X d):
    0 ≤ scaledDensity κ r z:=mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (κ.nonnegative _)

lemma scaledDensity_bound_one (κ:GeneralDensity d B) {r:ℝ} (hr:1≤r) (z:X d):
    ‖scaledDensity κ r z‖ ≤ B:=by
  have hp:0<r:=one_pos.trans_le hr
  have hB:0≤B:=(κ.nonnegative z).trans (κ.bounded z)
  rw [Real.norm_of_nonneg (scaledDensity_nonneg κ hp z)]
  unfold scaledDensity
  have H:(r^d)⁻¹≤1:=inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  exact (mul_le_mul H (κ.bounded _) (κ.nonnegative _) zero_le_one).trans_eq (one_mul _)

lemma scaledDensity_support (κ:GeneralDensity d B) {r:ℝ} (hr:0<r):
    Function.support (scaledDensity κ r)⊆closedBall 0 r:=by
  intro z hz
  have H:κ.density (r⁻¹ • z)≠0:=fun hn=>hz (by simp [scaledDensity,hn])
  have H':‖r⁻¹ • z‖≤1:=by simpa using κ.supported H
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),←div_eq_inv_mul,div_le_iff₀ hr,one_mul] at H'
  simpa using H'

/-- Exact physical density pairing for any real input. -/
theorem kernelAvg_density (κ:GeneralDensity d B) (f:X d→ℝ) (c:X d) {r:ℝ} (hr:0<r):
    kernelAvg κ f c r=∫y,f y*scaledDensity κ r (y-c) ∂volume:=by
  unfold kernelAvg
  rw [densityLaw_integral]
  let F:=fun z:X d=>κ.density z*f (c+r • z)
  have H:=scaled_translate_integral F hr c
  have he:∀y:X d,(r^d)⁻¹*F (r⁻¹ • (y-c))=f y*scaledDensity κ r (y-c):=by
    intro y
    unfold F scaledDensity
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,show c+(y-c)=y by abel]
    ring
  simp_rw [he] at H
  exact H.symm

lemma kernelAvgDerivative_density (κ:GeneralDensity d B) {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c v:X d) {r:ℝ} (hr:0<r):
    kernelAvgDerivative κ g c r v=∫y,fderiv ℝ g y v*scaledDensity κ r (y-c) ∂volume:=by
  rw [kernelAvgDerivative_apply κ hg]
  exact kernelAvg_density κ (fun y=>fderiv ℝ g y v) c hr

end
end R17
