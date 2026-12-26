import R324.ActualPositiveAnnulusVectorAllP
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
variable {I:Type*}[Fintype I]
lemma actualAnnulusAt_norm_majorize {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    ENNReal.ofReal ‖actualAnnulusAt K R f x‖≤positiveAnnulus K R (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  let ν:=annularAbsMeasure K
  letI : IsFiniteMeasure (annularAbsMeasure K):=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite (annularAbsMeasure K):=IsFiniteMeasure.toSigmaFinite _
  let F:Circle×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f (x-annulusShift R p)‖
  have hmF:Measurable F:=(hmf.comp (measurable_const.sub (annulusShift_measurable R))).norm.ennreal_ofReal
  have hN:ENNReal.ofReal ‖actualAnnulusAt K R f x‖≤∫⁻p,F p ∂ν:=by
    unfold actualAnnulusAt shiftConvolution
    rw [ofReal_norm_eq_enorm,annularAbsMeasure_lintegral hmK hK hmF]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    have hp:∀ᵐp:Circle×ℝ ∂annulusParamMeasure,p.2∈Ioc (1:ℝ) 2:=by
      unfold annulusParamMeasure
      exact (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hp] with p hp'
    rw [←ofReal_norm_eq_enorm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    apply mul_le_mul_right'
    unfold annulusWeight
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hp'.1])]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hp'.1.le))
  exact hN
lemma actual_positiveAnnulus_mass {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F):
    (∫⁻x,positiveAnnulus K R F x)=angularMass K*(∫⁻x,F x):=by
  let ν:=annularAbsMeasure K
  letI : IsFiniteMeasure ν:=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite ν:=IsFiniteMeasure.toSigmaFinite _
  have hm:Measurable (fun p:Plane×(Circle×ℝ)=>F (p.1-annulusShift R p.2)):=
    hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd))
  unfold positiveAnnulus
  rw [←lintegral_prod _ hm.aemeasurable,lintegral_prod_symm _ hm.aemeasurable]
  have he:∀p:Circle×ℝ,(∫⁻x:Plane,F (x-annulusShift R p))=∫⁻x,F x:=
    fun p=>lintegral_sub_right_eq_self (μ:=volume) F _
  simp_rw [he]
  rw [lintegral_const,annularAbsMeasure_mass hmK hK,mul_comm]

theorem actual_positive_annular_vector_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)):
    (∫⁻x,vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)≤(angularMass K)^2*(∫⁻x,vectorPosSq f x):=by
  let T:=fun i=>positiveAnnulus K (r i) (f i)
  have ht:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have h:∀i,(∫⁻x,(T i x)^2)≤(angularMass K)^2*(∫⁻x,(f i x)^2):=by
    intro i
    have hPt:=fun x=>positiveAnnulus_square_majorize hmK hK (r i) (hf i) x
    refine (lintegral_mono hPt).trans_eq ?_
    rw [lintegral_const_mul _ (positiveAnnulus_measurable hmK hK _ ((hf i).pow_const (2:ℕ))),
      actual_positiveAnnulus_mass hmK hK _ ((hf i).pow_const (2:ℕ))]
    ring
  unfold vectorPosSq
  rw [lintegral_finset_sum _ (fun i _=>(ht i).pow_const (2:ℕ)),
    lintegral_finset_sum _ (fun i _=>(hf i).pow_const (2:ℕ)),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>h i

def positiveAnnularVectorC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  if 2<p then (vectorAnnularHighC K (p/2))^(p/2)
  else if p<2 then (vectorAnnularHighC K (p/(p-1)/2))^(p/2)
  else (angularMass K)^2

theorem actual_positive_annular_vector_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{p:ℝ}
    (hM:∀i x,f i x≤M)(hM0:M≠⊤)(hp:1<p):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)^(p/2))≤
      positiveAnnularVectorC K p*(∫⁻x,(vectorPosSq f x)^(p/2)):=by
  unfold positiveAnnularVectorC
  split_ifs with h h'
  · exact actual_positive_annular_vector_above_two hmK hK r hr f hf hM hM0 (by linarith)
  · exact actual_positive_annular_vector_below_two hmK hK r hr f hf hM hM0 hp h'
  · have he:p=2:=by linarith
    rw [he,show (2:ℝ)/2=1 by norm_num]
    simp only [ENNReal.rpow_one]
    exact actual_positive_annular_vector_two hmK hK r f hf
/-- Actual complex rough-annulus vector Lp bound at *all* p>1,
independent of finite number of scales and actual choices of radii.
No cancellation or angular L² hypothesis is needed. -/
theorem actual_annular_vector_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){M p:ℝ}
    (hM:∀i x,‖f i x‖≤M)(hp:1<p):
    (∫⁻x,(vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x)^(p/2))≤
      positiveAnnularVectorC K p*(∫⁻x,(vectorSq f x)^(p/2)):=by
  let g:=fun i x=>ENNReal.ofReal ‖f i x‖
  have hg:∀i,Measurable (g i):=fun i=>(hf i).norm.ennreal_ofReal
  have hPt:∀x,vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x≤
      vectorPosSq (fun i=>positiveAnnulus K (r i) (g i)) x:=by
    intro x;unfold vectorSq vectorPosSq
    apply Finset.sum_le_sum
    intro i hi
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    exact pow_le_pow_left' (actualAnnulusAt_norm_majorize hmK hK _ (hf i) x) 2
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (by positivity:p/2≥0))).trans ?_
  have h:=actual_positive_annular_vector_Lp hmK hK r hr g hg (fun i x=>ENNReal.ofReal_le_ofReal (hM i x)) ENNReal.ofReal_ne_top hp
  refine h.trans_eq ?_
  unfold vectorPosSq vectorSq g
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
end
end R324
