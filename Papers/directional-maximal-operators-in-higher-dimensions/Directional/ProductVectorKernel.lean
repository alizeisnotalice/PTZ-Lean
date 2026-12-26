import Directional.ProductProfile
import Directional.SmoothLPVector
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

lemma productAxisAverage_bound {n:ℕ}(u:Fin n → V)(r:Fin n → PosRadius){f:V → ℝ≥0∞}
    {M:ℝ≥0∞}(hM:∀x,f x ≤ M)(x:V):productAxisAverage u r f x ≤ M:=
  (lintegral_mono (fun _=> hM _)).trans_eq (by simp)
lemma productAxisAverage_zero (u:Fin 0 → V)(r:Fin 0 → PosRadius)(f:V → ℝ≥0∞)(x:V):
    productAxisAverage u r f x=f x:=by
  unfold productAxisAverage
  simp

/-- Actual tensor probability vector bound, by repeated genuine
one-direction positive kernel estimates. Every input may have different
physical widths in every coordinate. -/
theorem productAxisAverage_vector {I:Type*}[Fintype I](n:ℕ)(u:Fin n → V)(r:I → Fin n → PosRadius)
    (f:I → V → ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}(hM:∀i x,f i x ≤ M)(hMt:M≠⊤)
    {p:ℝ}(hp:1 < p):
    (∫⁻x,(genericVectorSq (fun i=> productAxisAverage u (r i) (f i)) x)^(p/2)) ≤ 
      (axisVectorC p)^n*(∫⁻x,(genericVectorSq f x)^(p/2)):=by
  induction n with
  |zero =>
    have he:(fun i=>productAxisAverage u (r i) (f i))=f:=funext fun i=>funext (productAxisAverage_zero u (r i) (f i))
    rw [he,pow_zero,one_mul]
  |succ n ih => 
    let U:=fun k:Fin n=> u k.succ
    let R:=fun (i:I) (k:Fin n)=> (r i k.succ)
    let g:=fun i=> productAxisAverage U (R i) (f i)
    have hg:∀i,Measurable (g i):=fun i=> productAxisAverage_measurable U (R i) (hf i)
    have hG:∀i x,g i x ≤ M:=fun i x=> productAxisAverage_bound U (R i) (hM i) x
    have h:=ih U R
    let P:=dyadicAxisFamily (u 0) (fun i=> (r i 0))
    have hOuter:=P.vector_all_p g hg hG hMt hp
    have he:∀i x,productAxisAverage u (r i) (f i) x=P.T i (g i) x:=fun i x=> 
      productAxisAverage_succ u (r i) (f i) (hf i) x
    have hEq:(fun i=> productAxisAverage u (r i) (f i))=(fun i=> P.T i (g i)):=funext fun i=> funext (he i)
    rw [hEq]
    have hC:P.vectorC p=axisVectorC p:=rfl
    rw [hC] at hOuter
    refine hOuter.trans ((mul_le_mul_left' h _).trans_eq ?_)
    rw [pow_succ]
    ring

variable {d:ℕ}
/-- Diagonal normalization is an actual sum in the given orthonormal
coordinate space, not a formal determinant factor. -/
def diagonalShift (r:Fin d → PosRadius)(z:EVec d):EVec d:=
  ∑i,((r i).val*z i)•EuclideanSpace.single i (1:ℝ)
lemma diagonalShift_coord (r:Fin d → PosRadius)(z:EVec d)(i:Fin d):
    diagonalShift r z i=(r i).val*z i:=by
  unfold diagonalShift
  have h:=map_sum (PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin d=>ℝ) i)
    (fun j:Fin d=>((r j).val*z j)•EuclideanSpace.single j (1:ℝ)) Finset.univ
  change (∑j:Fin d,((r j).val*z j)•EuclideanSpace.single j (1:ℝ)) i=
    (∑j:Fin d,((r j).val*z j)*(EuclideanSpace.single j (1:ℝ)) i) at h
  rw [h,Finset.sum_eq_single i]
  · simp [EuclideanSpace.single_apply]
  · intro j hj hji
    simp [EuclideanSpace.single_apply,hji,hji.symm]
  · simp
lemma diagonalShift_measurable (r:Fin d → PosRadius):Measurable (diagonalShift r):=
  Finset.univ.measurable_sum (fun i _=> (((measurable_pi_apply i).comp
    (EuclideanSpace.measurableEquiv (Fin d)).measurable).const_mul _).smul_const _)
lemma diagonalShift_inner (r:Fin d → PosRadius)(z ξ:EVec d):
    ⟪diagonalShift r z,ξ⟫=⟪z,diagonalShift r ξ⟫:=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [diagonalShift_coord,RCLike.inner_apply',RCLike.conj_to_real]
  apply Finset.sum_congr rfl
  intro i hi
  ring

def rectSchwartzConv (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ)(f:EVec d → ℂ):EVec d → ℂ:=
  shiftConvolution volume (K:EVec d → ℂ) (diagonalShift r) f
lemma rectSchwartzConv_measurable (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){f:EVec d → ℂ}(hf:Measurable f):
    Measurable (rectSchwartzConv r K f):=by
  unfold rectSchwartzConv shiftConvolution
  have hm:Measurable (fun z:EVec d×EVec d=> K z.2*f (z.1-diagonalShift r z.2)):=
    (K.continuous.measurable.comp measurable_snd).mul (hf.comp (measurable_fst.sub
      ((diagonalShift_measurable r).comp measurable_snd)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
lemma rectSchwartzConv_continuous (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){f:EVec d → ℂ}
    (hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖ ≤ M):Continuous (rectSchwartzConv r K f):=
  shiftConvolution_continuous _ K.integrable (diagonalShift_measurable r) hf hM
lemma rectSchwartzConv_integrable (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){f:EVec d → ℂ}
    (hf:Measurable f)(hi:Integrable f):Integrable (rectSchwartzConv r K f):=
  shiftConvolution_integrable _ K.continuous.measurable K.integrable (diagonalShift_measurable r) hf hi
lemma rectSchwartzConv_bound (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){f:EVec d → ℂ}
    (hf:Measurable f){M:ℝ}(hM:∀x,‖f x‖ ≤ M)(x:EVec d):
    ‖rectSchwartzConv r K f x‖ ≤ M*(∫z:EVec d,‖K z‖):=
  shiftConvolution_bound _ K _ f K.integrable (diagonalShift_measurable r) hf hM x
lemma rectSchwartzConv_fourier (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){f:EVec d → ℂ}
    (hf:Measurable f)(hi:Integrable f)(ξ:EVec d):
    𝓕 (rectSchwartzConv r K f) ξ=𝓕 (K:EVec d → ℂ) (diagonalShift r ξ)*𝓕 f ξ:=by
  unfold rectSchwartzConv
  rw [actual_shiftConvolution_fourier _ K.continuous.measurable K.integrable (diagonalShift_measurable r) hf hi]
  congr 1
  unfold shiftMultiplier
  rw [Real.fourierIntegral_eq']
  apply integral_congr_ae
  filter_upwards with z
  rw [diagonalShift_inner,mul_comm,smul_eq_mul]

lemma productProfile_radial (z:EVec d):
    ENNReal.ofReal (((1+‖z‖)^(2*d:ℕ))⁻¹) ≤ 
      productProfile ((EuclideanSpace.measurableEquiv (Fin d)) z):=by
  have hP:0 < 1+‖z‖:=by positivity
  have hCoord:∀i:Fin d,|z i| ≤ ‖z‖:=fun i=> by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) z i
  unfold productProfile
  calc
    _=∏i:Fin d,ENNReal.ofReal (((1+‖z‖)^2)⁻¹):=by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←ENNReal.ofReal_pow (by positivity)]
      congr 1
      rw [inv_pow,←pow_mul]
    _ ≤ _:=by
      apply Finset.prod_le_prod'
      intro i hi
      change ENNReal.ofReal (((1+‖z‖)^2)⁻¹)≤ENNReal.ofReal (((1+|z i|)^2)⁻¹)
      have hQ:(1+|z i|)^2≤(1+‖z‖)^2:=pow_le_pow_left₀ (by positivity) (by linarith [hCoord i]) _
      exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (by positivity) (by positivity)).mpr hQ)

/-- True product-Schwartz kernel estimate with independently scaled axes,
obtained by normalized probability domination on the parameter space. -/
theorem rectSchwartzConv_majorant (r:Fin d → PosRadius)(K:SchwartzMap (EVec d) ℂ){C:ℝ}
    (hC:0 ≤ C)(hK:∀z,‖K z‖*(1+‖z‖)^(2*d:ℕ) ≤ C){f:EVec d → ℂ}(hf:Measurable f)(x:EVec d):
    ENNReal.ofReal ‖rectSchwartzConv r K f x‖ ≤ 
      (ENNReal.ofReal C*(16:ℝ≥0∞)^d)*productAxisAverage
        (fun i=> -EuclideanSpace.single i (1:ℝ)) r (fun y=> ENNReal.ofReal ‖f y‖) x:=by
  let e:=EuclideanSpace.measurableEquiv (Fin d)
  let F:=fun y:EVec d=> ENNReal.ofReal ‖f y‖
  let h:=fun z:Fin d → ℝ=> F (x+∑i,((r i).val*z i)•(-EuclideanSpace.single i (1:ℝ)))
  have hmF:Measurable F:=hf.norm.ennreal_ofReal
  have hmH:Measurable h:=hmF.comp (measurable_const.add (Finset.univ.measurable_sum
    (fun i _=> ((measurable_pi_apply i).const_mul _).smul_const _)))
  unfold rectSchwartzConv shiftConvolution
  rw [ofReal_norm_eq_enorm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hShift:∀z:EVec d,x-diagonalShift r z=x+∑i,((r i).val*(e z i))•(-EuclideanSpace.single i (1:ℝ)):=by
    intro z
    unfold diagonalShift
    simp_rw [smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
    rfl
  have hPt:∀z:EVec d,‖K z*f (x-diagonalShift r z)‖ₑ ≤ 
      ENNReal.ofReal C*(productProfile (e z)*h (e z)):=by
    intro z
    rw [←ofReal_norm_eq_enorm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _),hShift]
    change ENNReal.ofReal ‖K z‖*h (e z) ≤ _
    rw [←mul_assoc]
    apply mul_le_mul_right'
    refine le_trans ?_ (mul_le_mul_left' (productProfile_radial z) _)
    rw [←ENNReal.ofReal_mul hC,←div_eq_mul_inv]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 (hK z))
  refine (lintegral_mono hPt).trans ?_
  have hm:Measurable (fun z:Fin d → ℝ=> ENNReal.ofReal C*(productProfile z*h z)):=
    measurable_const.mul ((productProfile_measurable d).mul hmH)
  rw [(EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).lintegral_comp hm,
    lintegral_const_mul _ ((productProfile_measurable d).mul hmH)]
  refine (mul_le_mul_left' (productProfile_lintegral d h hmH) _).trans_eq ?_
  rw [←mul_assoc]
  rfl

theorem rectSchwartzConv_vector {I:Type*}[Fintype I](r:I → Fin d → PosRadius)(K:I → SchwartzMap (EVec d) ℂ)
    {C:ℝ}(hC:0 ≤ C)(hK:∀i z,‖K i z‖*(1+‖z‖)^(2*d:ℕ) ≤ C)
    (f:I → EVec d → ℂ)(hf:∀i,Measurable (f i)){M:ℝ}(hM:∀i x,‖f i x‖ ≤ M){p:ℝ}(hp:1 < p):
    (∫⁻x,(∑i,ENNReal.ofReal (‖rectSchwartzConv (r i) (K i) (f i) x‖^2))^(p/2)) ≤ 
      (ENNReal.ofReal C*(16:ℝ≥0∞)^d)^p*(axisVectorC p)^d*
      (∫⁻x,(∑i,ENNReal.ofReal (‖f i x‖^2))^(p/2)):=by
  let g:=fun i (x:EVec d)=> ENNReal.ofReal ‖f i x‖
  let A:=ENNReal.ofReal C*(16:ℝ≥0∞)^d
  let u:=fun i:Fin d=> -EuclideanSpace.single i (1:ℝ)
  let T:=fun i=> productAxisAverage u (r i) (g i)
  have hg:∀i,Measurable (g i):=fun i=> (hf i).norm.ennreal_ofReal
  have hmT:∀i,Measurable (T i):=fun i=> productAxisAverage_measurable u (r i) (hg i)
  have hG:∀i x,g i x ≤ ENNReal.ofReal M:=fun i x=> ENNReal.ofReal_le_ofReal (hM i x)
  have h:=productAxisAverage_vector d u r g hg hG ENNReal.ofReal_ne_top hp
  have hPt:∀x,(∑i,ENNReal.ofReal (‖rectSchwartzConv (r i) (K i) (f i) x‖^2))^(p/2) ≤ 
      A^p*(genericVectorSq T x)^(p/2):=by
    intro x
    have hPay:∀i,ENNReal.ofReal (‖rectSchwartzConv (r i) (K i) (f i) x‖^2) ≤ A^2*(T i x)^2:=by
      intro i
      rw [ENNReal.ofReal_pow (norm_nonneg _),←mul_pow]
      exact pow_le_pow_left' (rectSchwartzConv_majorant (r i) (K i) hC (hK i) (hf i) x) _
    have hS:∑i,ENNReal.ofReal (‖rectSchwartzConv (r i) (K i) (f i) x‖^2) ≤ A^2*genericVectorSq T x:=by
      unfold genericVectorSq
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=> hPay i)
    refine (ENNReal.rpow_le_rpow hS (by positivity:0 ≤ p/2)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
      show (2:ℕ)*(p/2)=p by push_cast;ring]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ ((genericVectorSq_measurable hmT).pow_const _)]
  refine (mul_le_mul_left' h _).trans_eq ?_
  unfold A g genericVectorSq
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
  ring

end
end Directional
