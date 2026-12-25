import R411.PositiveL2
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

def poissonFreq (r : ℝ) (s : ℝ) : ℂ := (Real.exp (-2*Real.pi*r*|s|):ℂ)
def conjugatePoissonFreq (r : ℝ) (s : ℝ) : ℂ := actualSign1D s*poissonFreq r s

def poissonKernel (r t : ℝ) : ℂ := (r/(Real.pi*(r^2+t^2)):ℝ)
def conjugatePoissonKernel (r t : ℝ) : ℂ := (t/(Real.pi*(r^2+t^2)):ℝ)

lemma poissonFreq_integrable (r : ℝ) (hr : 0<r) : Integrable (poissonFreq r) := by
  apply (abelExpAbs_integrable (2*Real.pi*r) (by positivity)).mono'
    (by unfold poissonFreq; fun_prop)
  filter_upwards with t
  unfold poissonFreq
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply le_of_eq
  congr 1
  ring

lemma conjugatePoissonFreq_integrable (r : ℝ) (hr : 0<r) : Integrable (conjugatePoissonFreq r) := by
  apply (poissonFreq_integrable r hr).norm.mono' ((actualSign1D_mikhlin 1).1.mul (by unfold poissonFreq; fun_prop)).aestronglyMeasurable
  filter_upwards with t
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans_eq (one_mul _)
  by_cases h : t=0
  · simp [h,actualSign1D]
  · have H := (actualSign1D_mikhlin 1).2.2.2 0 (by norm_num) t h
    simpa using H

lemma poissonKernel_integrable (r : ℝ) (hr : 0<r) : Integrable (poissonKernel r) := by
  let c := min (r^2) 1
  have hc : 0<c := lt_min (by positivity) (by norm_num)
  have h1 : ∀ t : ℝ,c*(1+t^2)≤r^2+t^2 := by
    intro t
    have H := mul_le_mul_of_nonneg_right (min_le_right (r^2) (1:ℝ)) (sq_nonneg t)
    have H' := min_le_left (r^2) (1:ℝ)
    unfold c
    nlinarith
  apply (integrable_inv_one_add_sq.const_mul (r/(Real.pi*c))).mono'
    (by unfold poissonKernel; exact (Complex.continuous_ofReal.measurable.comp (measurable_const.div (by fun_prop))).aestronglyMeasurable)
  filter_upwards with t
  unfold poissonKernel
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [← div_eq_mul_inv,div_div]
  apply div_le_div_of_nonneg_left hr.le (by positivity)
  calc
    _ = Real.pi*(c*(1+t^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h1 t) Real.pi_pos.le

lemma conjugatePoissonDiff_integrable (r R : ℝ) (hr : 0<r) (hR : 0<R) :
    Integrable (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t) := by
  let c := min (r^2) 1
  let C := min (R^2) 1
  have hc : 0<c := lt_min (by positivity) (by norm_num)
  have hC : 0<C := lt_min (by positivity) (by norm_num)
  have h1 : ∀ t : ℝ,c*(1+t^2)≤r^2+t^2 := by
    intro t
    have H := mul_le_mul_of_nonneg_right (min_le_right (r^2) (1:ℝ)) (sq_nonneg t)
    have H' := min_le_left (r^2) (1:ℝ)
    unfold c
    nlinarith
  have h2 : ∀ t : ℝ,C*(1+t^2)≤R^2+t^2 := by
    intro t
    have H := mul_le_mul_of_nonneg_right (min_le_right (R^2) (1:ℝ)) (sq_nonneg t)
    have H' := min_le_left (R^2) (1:ℝ)
    unfold C
    nlinarith
  have hmeas (r : ℝ) : Measurable (conjugatePoissonKernel r) :=
    Complex.continuous_ofReal.measurable.comp (measurable_id.div (by fun_prop))
  apply (integrable_inv_one_add_sq.const_mul (|R^2-r^2|/(Real.pi*c*C))).mono' ((hmeas r).sub (hmeas R)).aestronglyMeasurable
  filter_upwards with t
  rw [conjugatePoissonKernel,conjugatePoissonKernel,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    show t/(Real.pi*(r^2+t^2))-t/(Real.pi*(R^2+t^2))=t*(R^2-r^2)/(Real.pi*((r^2+t^2)*(R^2+t^2))) by
      field_simp [Real.pi_ne_zero,show r^2+t^2≠0 by positivity,show R^2+t^2≠0 by positivity]; ring,
    abs_div,abs_mul,abs_of_pos (show 0<Real.pi*((r^2+t^2)*(R^2+t^2)) by positivity)]
  have hden : Real.pi*(c*(1+t^2)*(C*(1+t^2)))≤Real.pi*((r^2+t^2)*(R^2+t^2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (h1 t) (h2 t) (by positivity : 0≤C*(1+t^2)) (by positivity : 0≤r^2+t^2)) Real.pi_pos.le
  have HT : |t|≤1+t^2 := by
    nlinarith [sq_nonneg (|t|-1),sq_abs t,abs_nonneg t]
  calc
    _ ≤ |t| *|R^2-r^2|/(Real.pi*(c*(1+t^2)*(C*(1+t^2)))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ (1+t^2)*|R^2-r^2|/(Real.pi*(c*(1+t^2)*(C*(1+t^2)))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right HT (abs_nonneg _)) (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero,hc.ne',hC.ne',show 1+t^2≠0 by positivity]; ring

def halfExp (r : ℝ) (c₁ c₂ : ℂ) (s : ℝ) : ℂ :=
  (Ioi (0:ℝ)).indicator (fun s=>c₁*(Real.exp (-2*Real.pi*r*s):ℂ)) s +
  (Iio (0:ℝ)).indicator (fun s=>c₂*(Real.exp (2*Real.pi*r*s):ℂ)) s

lemma halfExp_inverse (r t : ℝ) (hr : 0<r) (c₁ c₂ : ℂ) :
    𝓕⁻ (halfExp r c₁ c₂) t =
      c₁ / (2*(Real.pi:ℂ)*(↑r-Complex.I*↑t)) +
      c₂ / (2*(Real.pi:ℂ)*(↑r+Complex.I*↑t)) := by
  let a : ℂ := -2*(Real.pi:ℂ)*(↑r-Complex.I*↑t)
  let b : ℂ := -2*(Real.pi:ℂ)*(↑r+Complex.I*↑t)
  have ha : a.re<0 := by simp [a,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]; positivity
  have hb : b.re<0 := by simp [b,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]; positivity
  let g : ℝ→ℂ := (Ioi (0:ℝ)).indicator (fun s=>c₁*Complex.exp (a*s))
  let h : ℝ→ℂ := (Iio (0:ℝ)).indicator (fun s=>c₂*Complex.exp (b*(-s)))
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_mul_complex_Ioi ha 0).const_mul _)
  have hh : Integrable h := (integrable_indicator_iff measurableSet_Iio).mpr (by
    have H : IntegrableOn (fun s : ℝ=>c₂*Complex.exp (b*↑s)) (Ioi (-(0:ℝ))) := by simpa using (integrableOn_exp_mul_complex_Ioi hb 0).const_mul c₂
    simpa using H.comp_neg_Iio (c:=0))
  rw [Real.fourierIntegralInv_eq']
  have Hfun : (fun s : ℝ=>Complex.exp (↑(2*Real.pi*inner ℝ s t)*Complex.I) • halfExp r c₁ c₂ s)=g+h := by
    funext s
    unfold halfExp g h
    rw [smul_eq_mul,RCLike.inner_apply,starRingEnd_apply,star_trivial]
    simp only [Pi.add_apply]
    by_cases hs : 0<s
    · rw [indicator_of_mem (show s∈Ioi (0:ℝ) from hs),indicator_of_notMem (show s∉Iio (0:ℝ) from not_lt_of_ge hs.le),
        indicator_of_mem (show s∈Ioi (0:ℝ) from hs),indicator_of_notMem (show s∉Iio (0:ℝ) from not_lt_of_ge hs.le),add_zero,add_zero]
      rw [mul_left_comm,Complex.ofReal_exp,← Complex.exp_add]
      congr 2
      unfold a
      push_cast
      ring
    · by_cases hs' : s<0
      · rw [indicator_of_notMem (show s∉Ioi (0:ℝ) from hs),indicator_of_mem (show s∈Iio (0:ℝ) from hs'),
          indicator_of_notMem (show s∉Ioi (0:ℝ) from hs),indicator_of_mem (show s∈Iio (0:ℝ) from hs'),zero_add,zero_add]
        rw [mul_left_comm,Complex.ofReal_exp,← Complex.exp_add]
        congr 2
        unfold b
        push_cast
        ring
      · have h0 : s=0 := by linarith
        simp [h0]
  rw [Hfun]
  change (∫ s,g s+h s)=_
  rw [integral_add hg hh]
  have Hpos : (∫ s,g s)=c₁*(-1/a) := by
    unfold g
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_exp_mul_complex_Ioi ha 0]
    simp
  have Hneg : (∫ s,h s)=c₂*(-1/b) := by
    unfold h
    rw [integral_indicator measurableSet_Iio,← integral_Iic_eq_integral_Iio]
    have HC := integral_comp_neg_Ioi (0:ℝ) (fun s=>c₂*Complex.exp (b*(-s:ℝ)))
    simp only [neg_zero,neg_neg,Complex.ofReal_neg] at HC
    rw [← HC]
    rw [integral_const_mul,integral_exp_mul_complex_Ioi hb 0]
    simp
  rw [Hpos,Hneg]
  have hA : 2*(Real.pi:ℂ)*(↑r-Complex.I*↑t)≠0 := by
    intro H
    have := congrArg Complex.re H
    simp [Complex.mul_re,Complex.mul_im,Complex.sub_re] at this
    rcases this with H0|H0
    · exact Real.pi_ne_zero H0
    · exact hr.ne' H0
  have hB : 2*(Real.pi:ℂ)*(↑r+Complex.I*↑t)≠0 := by
    intro H
    have := congrArg Complex.re H
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re] at this
    rcases this with H0|H0
    · exact Real.pi_ne_zero H0
    · exact hr.ne' H0
  unfold a b
  field_simp [hA,hB]

lemma halfLap_pair_formula (r t : ℝ) (hr : 0<r) :
    ((1:ℂ)/(2*(Real.pi:ℂ)*(↑r-Complex.I*↑t))+
      1/(2*(Real.pi:ℂ)*(↑r+Complex.I*↑t)))=poissonKernel r t := by
  have hm : (↑r-Complex.I*↑t:ℂ)≠0 := by
    intro H
    exact hr.ne' (by simpa [Complex.mul_re] using congrArg Complex.re H)
  have hp : (↑r+Complex.I*↑t:ℂ)≠0 := by
    intro H
    exact hr.ne' (by simpa [Complex.mul_re] using congrArg Complex.re H)
  have hd : (↑r^2+↑t^2:ℂ)≠0 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  unfold poissonKernel
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,hm,hp,hd]
  ring_nf
  simp [Complex.I_sq]

lemma halfLap_odd_formula (r t : ℝ) (hr : 0<r) :
    ((-Complex.I)/(2*(Real.pi:ℂ)*(↑r-Complex.I*↑t))+
      Complex.I/(2*(Real.pi:ℂ)*(↑r+Complex.I*↑t)))=conjugatePoissonKernel r t := by
  have hm : (↑r-Complex.I*↑t:ℂ)≠0 := by
    intro H
    exact hr.ne' (by simpa [Complex.mul_re] using congrArg Complex.re H)
  have hp : (↑r+Complex.I*↑t:ℂ)≠0 := by
    intro H
    exact hr.ne' (by simpa [Complex.mul_re] using congrArg Complex.re H)
  have hd : (↑r^2+↑t^2:ℂ)≠0 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  unfold conjugatePoissonKernel
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,hm,hp,hd]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma poissonFreq_inverse (r : ℝ) (hr : 0<r) :
    𝓕⁻ (poissonFreq r)=poissonKernel r := by
  funext t
  have H : 𝓕⁻ (poissonFreq r) t=𝓕⁻ (halfExp r 1 1) t := by
    rw [Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
    apply integral_congr_ae
    have H0 : ∀ᵐ s : ℝ ∂volume, s≠0 := by rw [ae_iff]; simp
    filter_upwards [H0] with s hs
    congr 1
    rcases lt_or_gt_of_ne hs with h|h
    · rw [poissonFreq,abs_of_neg h,halfExp,indicator_of_notMem (show s∉Ioi (0:ℝ) from not_lt_of_ge h.le),
        indicator_of_mem (show s∈Iio (0:ℝ) from h),zero_add,one_mul]
      congr 2
      ring
    · rw [poissonFreq,abs_of_pos h,halfExp,indicator_of_mem (show s∈Ioi (0:ℝ) from h),
        indicator_of_notMem (show s∉Iio (0:ℝ) from not_lt_of_ge h.le),add_zero,one_mul]
  rw [H,halfExp_inverse r t hr,halfLap_pair_formula r t hr]

lemma conjugatePoissonFreq_inverse (r : ℝ) (hr : 0<r) :
    𝓕⁻ (conjugatePoissonFreq r)=conjugatePoissonKernel r := by
  have HE : conjugatePoissonFreq r=halfExp r (-Complex.I) Complex.I := by
    funext s
    by_cases hs : s=0
    · simp [hs,conjugatePoissonFreq,actualSign1D,halfExp]
    · rcases lt_or_gt_of_ne hs with h|h
      · rw [conjugatePoissonFreq,actualSign1D_neg h,poissonFreq,abs_of_neg h,halfExp,
          indicator_of_notMem (show s∉Ioi (0:ℝ) from not_lt_of_ge h.le),
          indicator_of_mem (show s∈Iio (0:ℝ) from h),zero_add]
        congr 2
        ring
      · rw [conjugatePoissonFreq,actualSign1D_pos h,poissonFreq,abs_of_pos h,halfExp,
          indicator_of_mem (show s∈Ioi (0:ℝ) from h),indicator_of_notMem (show s∉Iio (0:ℝ) from not_lt_of_ge h.le),add_zero]
  rw [HE]
  funext t
  rw [halfExp_inverse r t hr,halfLap_odd_formula r t hr]

lemma fourier_integrable_of_inverse_integrable {f : ℝ→ℂ} (h : Integrable (𝓕⁻ f)) :
    Integrable (𝓕 f) := by
  have H := ((LinearIsometryEquiv.neg ℝ : ℝ≃ₗᵢ[ℝ] ℝ).measurePreserving.integrable_comp h.aestronglyMeasurable).mpr h
  have HE : (𝓕⁻ f) ∘ (LinearIsometryEquiv.neg ℝ : ℝ≃ₗᵢ[ℝ] ℝ)=𝓕 f := by
    funext t
    change 𝓕⁻ f (-t)=𝓕 f t
    rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,neg_neg]
  rwa [HE] at H

lemma poissonKernel_fourier (r : ℝ) (hr : 0<r) :
    𝓕 (poissonKernel r)=poissonFreq r := by
  have H := poissonFreq_inverse r hr
  have Hi : Integrable (𝓕⁻ (poissonFreq r)) := by rw [H]; exact poissonKernel_integrable r hr
  have hc : Continuous (poissonFreq r) := by unfold poissonFreq; fun_prop
  have HF := hc.fourier_inversion_inv (poissonFreq_integrable r hr) (fourier_integrable_of_inverse_integrable Hi)
  rwa [H] at HF

lemma conjugatePoissonDiff_inverse (r R : ℝ) (hr : 0<r) (hR : 0<R) :
    𝓕⁻ (fun s=>conjugatePoissonFreq r s-conjugatePoissonFreq R s) =
      fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t := by
  funext t
  rw [← congrFun (conjugatePoissonFreq_inverse r hr) t,← congrFun (conjugatePoissonFreq_inverse R hR) t]
  simp only [Real.fourierIntegralInv_eq',smul_eq_mul,mul_sub]
  apply integral_sub
  · exact (conjugatePoissonFreq_integrable r hr).bdd_mul (by fun_prop)
      ⟨1,fun s=>by rw [Complex.norm_exp]; simp⟩
  · exact (conjugatePoissonFreq_integrable R hR).bdd_mul (by fun_prop)
      ⟨1,fun s=>by rw [Complex.norm_exp]; simp⟩

lemma conjugatePoissonDiff_continuous (r R : ℝ) :
    Continuous (fun s=>conjugatePoissonFreq r s-conjugatePoissonFreq R s) := by
  rw [continuous_iff_continuousOn_univ,← Iic_union_Ici (a:=(0:ℝ))]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Iic isClosed_Ici
  · apply (show ContinuousOn (fun s=>Complex.I*(poissonFreq r s-poissonFreq R s)) (Iic (0:ℝ)) by unfold poissonFreq; fun_prop).congr
    intro s hs
    change s≤0 at hs
    rcases lt_or_eq_of_le hs with h|h
    · simp [conjugatePoissonFreq,actualSign1D_neg h,mul_sub]
    · simp [h,conjugatePoissonFreq,actualSign1D,poissonFreq]
  · apply (show ContinuousOn (fun s=>-Complex.I*(poissonFreq r s-poissonFreq R s)) (Ici (0:ℝ)) by unfold poissonFreq; fun_prop).congr
    intro s hs
    change 0≤s at hs
    rcases lt_or_eq_of_le hs with h|h
    · simp [conjugatePoissonFreq,actualSign1D_pos h,mul_sub]
    · simp [← h,conjugatePoissonFreq,actualSign1D,poissonFreq]

/-- Actual ordinary Fourier transforms of each positive Poisson kernel and
of each integrable conjugate-Poisson difference. No distributional premise. -/
theorem conjugatePoissonDiff_fourier (r R : ℝ) (hr : 0<r) (hR : 0<R) :
    𝓕 (fun t=>conjugatePoissonKernel r t-conjugatePoissonKernel R t)=
      fun s=>conjugatePoissonFreq r s-conjugatePoissonFreq R s := by
  have H := conjugatePoissonDiff_inverse r R hr hR
  have Hi : Integrable (𝓕⁻ (fun s=>conjugatePoissonFreq r s-conjugatePoissonFreq R s)) := by
    rw [H]; exact conjugatePoissonDiff_integrable r R hr hR
  have HF := (conjugatePoissonDiff_continuous r R).fourier_inversion_inv
    ((conjugatePoissonFreq_integrable r hr).sub (conjugatePoissonFreq_integrable R hR))
    (fourier_integrable_of_inverse_integrable Hi)
  rwa [H] at HF

end
end R411
