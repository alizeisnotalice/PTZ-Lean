import Directional.CompactSchwartz
import Directional.PolynomialProfile
import R324.ActualShiftMultiplier
namespace Directional
open MeasureTheory Set Filter Complex Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

def axisSchwartzConv (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ)(f:V → ℂ):V → ℂ:=
  shiftConvolution volume (K:ℝ → ℂ) (fun s:ℝ=> (r.val*s)•u) f
lemma axisSchwartzConv_apply (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ)(f:V → ℂ)(x:V):
    axisSchwartzConv r u K f x=∫s:ℝ,K s*f (x-(r.val*s)•u):=rfl
lemma axisSchwartzConv_measurable (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){f:V → ℂ}(hf:Measurable f):
    Measurable (axisSchwartzConv r u K f):=by
  have hm:Measurable (fun z:V×ℝ=> K z.2*f (z.1-(r.val*z.2)•u)):=
    (K.continuous.measurable.comp measurable_snd).mul (hf.comp (measurable_fst.sub
      ((measurable_snd.const_mul r.val).smul_const u)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
lemma axisSchwartzConv_integrable (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){f:V → ℂ}
    (hf:Measurable f)(hi:Integrable f):Integrable (axisSchwartzConv r u K f):=
  shiftConvolution_integrable _ K.continuous.measurable K.integrable ((measurable_id.const_mul r.val).smul_const u) hf hi
lemma axisSchwartzConv_continuous (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){f:V → ℂ}
    (hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖ ≤ M):Continuous (axisSchwartzConv r u K f):=
  shiftConvolution_continuous _ K.integrable ((measurable_id.const_mul r.val).smul_const u) hf hM
lemma axisSchwartzConv_bound (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){f:V → ℂ}
    (hf:Measurable f){M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:V):
    ‖axisSchwartzConv r u K f x‖ ≤ M*(∫s:ℝ,‖K s‖):=
  shiftConvolution_bound _ K _ f K.integrable ((measurable_id.const_mul r.val).smul_const u) hf hM x
lemma axisSchwartzConv_fourier (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){f:V → ℂ}
    (hf:Measurable f)(hi:Integrable f)(ξ:V):
    𝓕 (axisSchwartzConv r u K f) ξ=𝓕 (K:ℝ → ℂ) (r.val*⟪u,ξ⟫)*𝓕 f ξ:=by
  unfold axisSchwartzConv
  have h:=actual_shiftConvolution_fourier (ν:=volume) (h:=K) (z:=fun s:ℝ=> (r.val*s)•u)
    K.continuous.measurable K.integrable ((measurable_id.const_mul r.val).smul_const u) hf hi ξ
  rw [h]
  congr 1
  unfold shiftMultiplier
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with s
  rw [real_inner_smul_left,smul_eq_mul,mul_comm (K s)]
  congr 2
  push_cast
  ring

/-- A Schwartz kernel at arbitrary positive physical scale is dominated
by the actual dyadic interval probability mixture. -/
theorem axisSchwartzConv_majorant (r:PosRadius)(u:V)(K:SchwartzMap ℝ ℂ){C:ℝ}
    (hC:0 ≤ C)(hK:∀s,‖K s‖*(1+|s|)^2 ≤ C)
    {f:V → ℂ}(hf:Measurable f)(x:V):
    ENNReal.ofReal ‖axisSchwartzConv r u K f x‖ ≤ 
      (ENNReal.ofReal C*16)*positiveAxisConv (dyadicProbability r) u (fun x=> ENNReal.ofReal ‖f x‖) x:=by
  let F:=fun y=> ENNReal.ofReal ‖f y‖
  let h:=fun s:ℝ=> F (x-(r.val*s)•u)
  have hmF:Measurable F:=hf.norm.ennreal_ofReal
  have hmH:Measurable h:=hmF.comp (measurable_const.sub ((measurable_id.const_mul r.val).smul_const u))
  rw [axisSchwartzConv_apply,ofReal_norm_eq_enorm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hPt:∀s:ℝ,‖K s*f (x-(r.val*s)•u)‖ₑ ≤ ENNReal.ofReal C*(polynomialProfile s*h s):=by
    intro s
    rw [←ofReal_norm_eq_enorm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _),←mul_assoc]
    apply mul_le_mul_right'
    unfold polynomialProfile
    rw [←ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    rw [←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).2 (hK s)
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (polynomialProfile_measurable.mul hmH)]
  refine (mul_le_mul_left' (polynomialProfile_lintegral hmH) _).trans_eq ?_
  rw [←mul_assoc]
  congr 1
  unfold h
  have hm:Measurable (fun s:ℝ=> F (x-s•u)):=hmF.comp (measurable_const.sub (measurable_id.smul_const u))
  have hScale:=lintegral_map (μ:=dyadicProbability unitRadius) hm (show Measurable (fun s:ℝ=> r.val*s) from measurable_const.mul measurable_id)
  rw [dyadicProbability_scale r] at hScale
  rw [←hScale]
  unfold positiveAxisConv
  conv_lhs=> rw [←dyadicProbability_symm r]
  rw [lintegral_map hm measurable_neg]
  simp_rw [neg_smul,sub_neg_eq_add]
  rfl

/-- Independent widths and independent kernels with one common normalized
Schwartz envelope are paid by the actual positive vector family. -/
theorem axisSchwartzConv_vector {I:Type*}[Fintype I](r:I → PosRadius)(u:V)
    (K:I → SchwartzMap ℝ ℂ){C:ℝ}(hC:0 ≤ C)(hK:∀i s,‖K i s‖*(1+|s|)^2 ≤ C)
    (f:I → V → ℂ)(hf:∀i,Measurable (f i)){M:ℝ}(hM:∀i x,‖f i x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑i,ENNReal.ofReal (‖axisSchwartzConv (r i) u (K i) (f i) x‖^2))^(p/2)) ≤ 
      (ENNReal.ofReal C*16)^p*(dyadicAxisFamily u r).vectorC p*
      (∫⁻x,(∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2)):=by
  let P:=dyadicAxisFamily u r
  let g:=fun i (x:V)=> ENNReal.ofReal ‖f i x‖
  let A:=ENNReal.ofReal C*16
  have hg:∀i,Measurable (g i):=fun i=> (hf i).norm.ennreal_ofReal
  have hG:∀i x,g i x ≤ ENNReal.ofReal M:=fun i x=> ENNReal.ofReal_le_ofReal (hM i x)
  have h:=P.vector_all_p g hg hG ENNReal.ofReal_ne_top hp
  have hPt:∀x,(∑i,ENNReal.ofReal (‖axisSchwartzConv (r i) u (K i) (f i) x‖^2))^(p/2) ≤ 
      A^p*(genericVectorSq (fun i=> P.T i (g i)) x)^(p/2):=by
    intro x
    have hPay:∀i,ENNReal.ofReal (‖axisSchwartzConv (r i) u (K i) (f i) x‖^2) ≤ A^2*(P.T i (g i) x)^2:=by
      intro i
      rw [ENNReal.ofReal_pow (norm_nonneg _),←mul_pow]
      exact pow_le_pow_left' (axisSchwartzConv_majorant (r i) u (K i) hC (hK i) (hf i) x) _
    have hS:∑i,ENNReal.ofReal (‖axisSchwartzConv (r i) u (K i) (f i) x‖^2) ≤ A^2*genericVectorSq (fun i=> P.T i (g i)) x:=by
      unfold genericVectorSq
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=> hPay i)
    refine (ENNReal.rpow_le_rpow hS (by positivity:0 ≤ p/2)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
      show (2:ℕ)*(p/2)=p by push_cast;ring]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ ((genericVectorSq_measurable (fun i=> P.measurable_T i (hg i))).pow_const _)]
  refine (mul_le_mul_left' h _).trans_eq ?_
  unfold A g genericVectorSq
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
  ring

end
end Directional
