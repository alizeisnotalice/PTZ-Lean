import R136.BVTranslationLimit
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1000000

lemma mollification_error_bound_ae {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (x:BVSpace d):
    ENNReal.ofReal |mollification u n x-u x|≤
      ∫⁻ y,ENNReal.ofReal ((shrinkingBump d n).normed volume y)*ENNReal.ofReal |u (x-y)-u x| := by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hI:Integrable (fun y=>k y*u (x-y)) volume:=
    hkS.convolutionExists_left (lsmul ℝ ℝ) hkC hu x
  have hI':Integrable (fun y=>k y*u x) volume:=hkI.mul_const _
  have hE:Integrable (fun y=>k y*(u (x-y)-u x)) volume := by
    simpa only [mul_sub] using hI.sub hI'
  have hflip:mollification u n = k ⋆[lsmul ℝ ℝ,volume] u := by
    unfold mollification
    have hL:(lsmul ℝ ℝ (E:=ℝ)).flip=lsmul ℝ ℝ := by ext a b; simp [lsmul_apply,mul_comm]
    rw [←convolution_flip,hL]
  have heq:mollification u n x-u x=∫ y,k y*(u (x-y)-u x):=by
    simp_rw [mul_sub]
    rw [integral_sub hI hI',integral_mul_const,φ.integral_normed,one_mul,hflip]
    rfl
  rw [heq,←Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  apply lintegral_congr
  intro y
  rw [norm_mul,Real.norm_of_nonneg (φ.nonneg_normed (μ:=volume) y),Real.norm_eq_abs,
    ENNReal.ofReal_mul (φ.nonneg_normed (μ:=volume) y)]


/-- Exact L¹ approximation budget from the genuine global BV translation
inequality. The datum itself need only be locally integrable. -/
theorem bv_mollification_L1_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ):
    (∫⁻ x,ENNReal.ofReal |mollification u n x-u x|)≤
      ENNReal.ofReal (shrinkingBump d n).rOut*G.mass univ := by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hm:Measurable k:=hkC.measurable
  have hsub:QuasiMeasurePreserving (fun z:BVSpace d×BVSpace d=>z.1-z.2)
      ((volume:Measure (BVSpace d)).prod volume) (volume:Measure (BVSpace d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hprod:AEMeasurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (k z.2)*
      ENNReal.ofReal |u (z.1-z.2)-u z.1|) (volume.prod volume) := by
    exact (hm.comp measurable_snd).ennreal_ofReal.aemeasurable.mul
      ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hsub).sub
        (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).abs.ennreal_ofReal
  calc
    _≤∫⁻ x,∫⁻ y,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|:=lintegral_mono fun x=>mollification_error_bound_ae hu n x
    _=∫⁻ y,∫⁻ x,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|:=lintegral_lintegral_swap hprod
    _≤∫⁻ y,ENNReal.ofReal (k y)*(ENNReal.ofReal ‖y‖*G.mass univ):=by
      apply lintegral_mono
      intro y
      have hy:AEMeasurable (fun x:BVSpace d=>ENNReal.ofReal |u (x-y)-u x|) volume:=
        ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving (measurePreserving_sub_right volume y).quasiMeasurePreserving).sub
        hu.aestronglyMeasurable.aemeasurable).abs.ennreal_ofReal
      change (∫⁻ x,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|)≤ENNReal.ofReal (k y)*(ENNReal.ofReal ‖y‖*G.mass univ)
      rw [lintegral_const_mul'' _ hy]
      apply mul_le_mul_left'
      simpa [sub_eq_add_neg] using bv_translation_lintegral hu G (-y)
    _≤∫⁻ y,ENNReal.ofReal (k y)*(ENNReal.ofReal φ.rOut*G.mass univ):=by
      apply lintegral_mono
      intro y
      by_cases hy:y∈Function.support k
      · have hy':‖y‖<φ.rOut:=by
          change y∈Function.support (φ.normed volume) at hy
          rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hy
          exact hy
        exact mul_le_mul_left' (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hy'.le) _) _
      · have hky:k y=0:=by by_contra h;exact hy h
        simp [hky]
    _ = _ := by
      rw [lintegral_mul_const _ hm.ennreal_ofReal,←ofReal_integral_eq_lintegral_ofReal hkI
        (Eventually.of_forall (φ.nonneg_normed (μ:=volume)))]
      change ENNReal.ofReal (∫ y,φ.normed volume y)*(ENNReal.ofReal φ.rOut*G.mass univ)=_
      rw [φ.integral_normed,ENNReal.ofReal_one,one_mul]

end
end R136
