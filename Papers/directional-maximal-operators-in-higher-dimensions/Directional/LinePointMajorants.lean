import Directional.LowLineKernel
import Directional.ActualCoordinateStrong
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}
def smoothLinePointC:ℝ≥0∞:=ENNReal.ofReal (Classical.choose (schwartz_one_add_decay lineMajorant 2))*16
def lowLinePointC (n:ℕ):ℝ≥0∞:=ENNReal.ofReal (Classical.choose (schwartz_one_add_decay (lowLineKernel n) (2*(n+1))))*(16:ℝ≥0∞)^(n+1)
lemma smoothLinePointC_finite:smoothLinePointC≠⊤:=by unfold smoothLinePointC;exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
lemma lowLinePointC_finite (n:ℕ):lowLinePointC n≠⊤:=by unfold lowLinePointC;exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
lemma smoothLine_point_upper (r:PosRadius)(u:DSpace n){f:DSpace n→ℂ}(hf:Measurable f)(x:DSpace n):
    ENNReal.ofReal ‖smoothLine r u f x‖≤smoothLinePointC*lineMax {u} (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  obtain ⟨hC,hK⟩:=Classical.choose_spec (schwartz_one_add_decay lineMajorant 2)
  exact (axisSchwartzConv_majorant r u lineMajorant hC.le (fun s=>by simpa [Real.norm_eq_abs] using hK s) hf x).trans
    (mul_le_mul_left' (dyadicProbability_axisConv_le_max r u _ x) smoothLinePointC)
lemma lowLine_point_upper (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i){f:DSpace n→ℂ}(hf:Measurable f)(x:DSpace n):
    ENNReal.ofReal ‖lowLine r u hu f x‖≤lowLinePointC n*coordinateStrong (n+1) (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  obtain ⟨hC,hK⟩:=Classical.choose_spec (schwartz_one_add_decay (lowLineKernel n) (2*(n+1)))
  exact (rectSchwartzConv_majorant (coordRadius r u hu) (lowLineKernel n) hC.le hK hf x).trans
    (mul_le_mul_left' (productAxisAverage_le_coordinateStrong _ _ _ hf.norm.ennreal_ofReal x) (lowLinePointC n))

lemma lineAverage_normalized (r:PosRadius)(u:DSpace n){F:DSpace n→ℝ≥0∞}(hF:Measurable F)(x:DSpace n):
    lineAverage F x u r.val=(1/2:ℝ≥0∞)*(∫⁻s in Icc (-1:ℝ) 1,F (x-(r.val*s)•u)):=by
  have hs:=boxProbability_scale r 0
  have he:dyadicExpand unitRadius 0=unitRadius:=by apply Subtype.ext;norm_num [dyadicExpand,unitRadius]
  have he':dyadicExpand r 0=r:=by apply Subtype.ext;norm_num [dyadicExpand]
  rw [he,he'] at hs
  rw [←boxProbability_axisConv,positiveAxisConv,←hs]
  have hm0:Measurable (fun s:ℝ=>F (x+s•u)):=hF.comp (measurable_const.add (measurable_id.smul_const u))
  have hm1:Measurable (fun s:ℝ=>r.val*s):=measurable_const.mul measurable_id
  rw [lintegral_map hm0 hm1]
  have hM:Measurable (fun s:ℝ=>F (x+(r.val*s)•u)):=hF.comp (measurable_const.add ((measurable_id.const_mul r.val).smul_const u))
  conv_lhs=> rw [←boxProbability_symm unitRadius]
  rw [lintegral_map hM measurable_neg]
  simp_rw [mul_neg,neg_smul,←sub_eq_add_neg]
  unfold boxProbability unitRadius
  rw [lintegral_smul_measure,smul_eq_mul]
  norm_num

lemma smoothLine_point_lower (r:PosRadius)(u:DSpace n){f:DSpace n→ℂ}(hf:Measurable f)
    (hF:∀x,f x=((‖f x‖:ℝ):ℂ)){M:ℝ}(hM:∀x,‖f x‖≤M)(x:DSpace n):
    lineAverage (fun y=>ENNReal.ofReal ‖f y‖) x u r.val≤ENNReal.ofReal ‖smoothLine r u f x‖:=by
  let F:=fun y:DSpace n=>ENNReal.ofReal ‖f y‖
  have hm:Measurable F:=hf.norm.ennreal_ofReal
  rw [lineAverage_normalized r u hm]
  have he:∀s:ℝ,lineMajorant s*f (x-(r.val*s)•u)=
      (((lineMajorant s).re*‖f (x-(r.val*s)•u)‖:ℝ):ℂ):=by
    intro s
    nth_rw 1 [(lineMajorant_real_nonneg s).1,hF (x-(r.val*s)•u)]
    push_cast
    rfl
  have hI:Integrable (fun s:ℝ=>(lineMajorant s).re*‖f (x-(r.val*s)•u)‖):=by
    apply (lineMajorant.integrable.norm.const_mul M).mono'
      ((Complex.continuous_re.measurable.comp lineMajorant.continuous.measurable).mul
        (hf.norm.comp (measurable_const.sub ((measurable_id.const_mul r.val).smul_const u)))).aestronglyMeasurable
    filter_upwards with s
    change ‖(lineMajorant s).re*‖f (x-(r.val*s)•u)‖‖≤M*‖lineMajorant s‖
    rw [Real.norm_of_nonneg (mul_nonneg (lineMajorant_real_nonneg s).2 (norm_nonneg _)),mul_comm M]
    exact mul_le_mul (Complex.re_le_norm _) (hM _) (norm_nonneg _) (norm_nonneg _)
  unfold smoothLine
  rw [axisSchwartzConv_apply]
  simp_rw [he,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun s=>mul_nonneg (lineMajorant_real_nonneg s).2 (norm_nonneg _))),
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun s=>mul_nonneg (lineMajorant_real_nonneg s).2 (norm_nonneg _)))]
  refine (mul_le_of_le_one_left' (by norm_num: (1/2:ℝ≥0∞)≤1)).trans ?_
  rw [←lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro s
  by_cases hs:s∈Icc (-1:ℝ) 1
  · rw [indicator_of_mem hs]
    change ENNReal.ofReal ‖f (x-(r.val*s)•u)‖ ≤ ENNReal.ofReal ((lineMajorant s).re*‖f (x-(r.val*s)•u)‖)
    rw [ENNReal.ofReal_mul (lineMajorant_real_nonneg s).2]
    exact le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal (lineMajorant_ge_one (abs_le.mpr ⟨hs.1,hs.2⟩)))
  · rw [indicator_of_notMem hs]
    exact bot_le

end
end Directional
