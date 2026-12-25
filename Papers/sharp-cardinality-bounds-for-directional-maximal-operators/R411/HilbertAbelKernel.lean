import R411.HilbertSchwartzPV
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def abelKernelCore (ε : ℝ) (t : ℝ) : ℂ :=
  ((Real.pi:ℂ)⁻¹)*(Real.exp (-ε*|t|):ℂ)*(t:ℂ)⁻¹

def symmetricTail (r : ℝ) : Set ℝ := {t : ℝ | r < |t|}

def abelKernel (ε r : ℝ) : ℝ→ℂ :=
  (symmetricTail r).indicator (abelKernelCore ε)

lemma measurable_symmetricTail (r : ℝ) : MeasurableSet (symmetricTail r) := by
  unfold symmetricTail
  exact measurableSet_lt measurable_const continuous_abs.measurable

lemma abelKernel_measurable (ε r : ℝ) : Measurable (abelKernel ε r) := by
  unfold abelKernel abelKernelCore
  refine Measurable.indicator ?_ (measurable_symmetricTail _)
  exact (measurable_const.mul (by fun_prop)).mul Complex.continuous_ofReal.measurable.inv

lemma abelExpAbs_integrable (ε : ℝ) (he : 0<ε) :
    Integrable (fun t : ℝ=>Real.exp (-ε*|t|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic he 0).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Iic] with t ht
    rw [abs_of_nonpos ht]
    congr 1
    ring
  · apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [abs_of_pos ht]

lemma abelKernel_integrable (ε r : ℝ) (he : 0<ε) (hr : 0<r) :
    Integrable (abelKernel ε r) := by
  apply ((abelExpAbs_integrable ε he).const_mul (Real.pi⁻¹*r⁻¹)).mono'
    (abelKernel_measurable ε r).aestronglyMeasurable
  filter_upwards with t
  by_cases ht : t∈symmetricTail r
  · have ht' : r < |t| := ht
    rw [abelKernel,indicator_of_mem ht,abelKernelCore,norm_mul,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      norm_inv,Complex.norm_real,Real.norm_eq_abs]
    have H := mul_le_mul_of_nonneg_left (inv_anti₀ hr ht'.le)
      (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Real.exp_pos (-ε*|t|)).le)
    exact H.trans_eq (by ring)
  · rw [abelKernel,indicator_of_notMem ht,norm_zero]
    positivity

lemma abelKernelCore_odd (ε t : ℝ) :
    abelKernelCore ε (-t)= -abelKernelCore ε t := by
  simp [abelKernelCore]

lemma symmetricTail_eq (r : ℝ) :
    symmetricTail r=Ioi r∪Iio (-r) := by
  ext t
  simp only [symmetricTail,mem_setOf_eq,mem_union,mem_Ioi,mem_Iio,lt_abs]
  constructor <;> intro h <;> rcases h with h|h
  · exact Or.inl h
  · exact Or.inr (by linarith)
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Pair actual positive and negative halves for any bounded measurable test. -/
lemma abelKernel_pair (ε r : ℝ) (he : 0<ε) (hr : 0<r)
    (h : ℝ→ℂ) (hh : Measurable h) (hb : ∃ C,∀ t,‖h t‖≤C) :
    (∫ t, abelKernel ε r t*h t) =
      ∫ t in Ioi r, abelKernelCore ε t*(h t-h (-t)) := by
  have H : Integrable (fun t=>abelKernel ε r t*h t) := by
    simpa only [mul_comm] using (abelKernel_integrable ε r he hr).bdd_mul hh.aestronglyMeasurable hb
  have Hfun : (fun t=>abelKernel ε r t*h t) =
      (symmetricTail r).indicator (fun t=>abelKernelCore ε t*h t) := by
    funext t
    by_cases ht : t∈symmetricTail r <;> simp [abelKernel,Set.indicator,ht]
  rw [Hfun] at H
  have Ht : IntegrableOn (fun t=>abelKernelCore ε t*h t) (symmetricTail r) :=
    (integrable_indicator_iff (measurable_symmetricTail r)).mp H
  rw [symmetricTail_eq, integrableOn_union] at Ht
  have hneg : IntegrableOn (fun t=>abelKernelCore ε (-t)*h (-t)) (Ioi r) := Ht.2.comp_neg_Ioi
  rw [Hfun,integral_indicator (measurable_symmetricTail r),symmetricTail_eq,
    setIntegral_union (by
      refine disjoint_left.2 ?_; intro t h1 h2
      exact not_lt_of_ge (by linarith [show r<t from h1]) (show t< -r from h2))
      measurableSet_Iio Ht.1 Ht.2, ← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi,
    ← integral_add Ht.1 hneg]
  apply integral_congr_ae
  filter_upwards with t
  rw [abelKernelCore_odd]
  ring

lemma actualLineConv_abel_pair {n : ℕ} (v : DVec n) (ε r : ℝ) (he : 0<ε) (hr : 0<r)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    actualLineConv v (abelKernel ε r) f x =
      ((Real.pi:ℂ)⁻¹)*∫ t in Ioi r, (Real.exp (-ε*t):ℂ)*oddLineQuotient v f x t := by
  unfold actualLineConv
  rw [abelKernel_pair ε r he hr (fun t=>f (x-t•v)) (f.continuous.measurable.comp (by fun_prop))
    ⟨_,fun t=>SchwartzMap.norm_le_seminorm ℝ f _⟩,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  unfold abelKernelCore oddLineQuotient
  rw [abs_of_pos (hr.trans ht),neg_smul,sub_neg_eq_add]
  ring

lemma exp_phase_difference (b t : ℝ) :
    Complex.exp (↑(-b*t)*Complex.I)-Complex.exp (↑(-b*(-t))*Complex.I) =
      -2*Complex.I*(Real.sin (b*t):ℂ) := by
  have H1 : (-(b)*t:ℝ)=-(b*t) := by ring
  have H2 : (-b*(-t):ℝ)=b*t := by ring
  rw [H1,H2,Complex.exp_mul_I,Complex.exp_mul_I]
  simp [Real.sin_neg,Real.cos_neg]
  ring

lemma abelKernel_fourier (ε r s : ℝ) (he : 0<ε) (hr : 0<r) :
    𝓕 (abelKernel ε r) s =
      (-2*Complex.I/(Real.pi:ℂ)) *
      ((∫ t in Ioi r, Real.exp (-ε*t)*Real.sin (2*Real.pi*s*t)/t : ℝ):ℂ) := by
  rw [Real.fourierIntegral_eq']
  simp only [smul_eq_mul,RCLike.inner_apply,starRingEnd_apply,star_trivial]
  let h : ℝ→ℂ := fun t=>Complex.exp (↑(-(2*Real.pi*s)*t)*Complex.I)
  have hh : Continuous h := by unfold h; fun_prop
  have hnorm : ∀ t, ‖h t‖≤1 := by intro t; unfold h; rw [Complex.norm_exp]; simp
  have Hfun : (fun t : ℝ=> Complex.exp (↑(-2*Real.pi*(s*t))*Complex.I)*abelKernel ε r t)=
      fun t=>abelKernel ε r t*h t := by
    funext t
    rw [mul_comm]
    congr 3
    ring
  rw [Hfun,abelKernel_pair ε r he hr h hh.measurable ⟨1,hnorm⟩,← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have ht' : 0<t := hr.trans ht
  rw [show h t-h (-t)= -2*Complex.I*(Real.sin (2*Real.pi*s*t):ℂ) from
    exp_phase_difference (2*Real.pi*s) t,abelKernelCore,abs_of_pos ht']
  push_cast
  ring

end
end R411
