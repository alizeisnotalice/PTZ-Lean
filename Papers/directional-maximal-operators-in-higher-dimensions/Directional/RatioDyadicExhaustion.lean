import Directional.RatioRectSynthesis
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000
variable {n:ℕ}
def dyadicBox (N:ℕ):Finset ℤ:=(Finset.range (2*N+1)).image (fun j:ℕ=>-(N:ℤ)+(j:ℤ))
lemma dyadicBox_sum (N:ℕ)(x:ℝ):
    (∑j:dyadicBox N,dyadicCutoff ((2:ℝ)^j.val*x))=
      (dyadicBump ((2:ℝ)^(-(N:ℤ))*x):ℂ)-(dyadicBump ((2:ℝ)^((N:ℤ)+1)*x):ℂ):=by
  rw [Finset.univ_eq_attach,Finset.sum_attach (dyadicBox N) (fun j:ℤ=>dyadicCutoff ((2:ℝ)^j*x))]
  unfold dyadicBox
  rw [Finset.sum_image (fun j _ k _ h=>by omega)]
  rw [dyadicCutoff_telescope]
  have he:-(N:ℤ)+((2*N+1:ℕ):ℤ)=(N:ℤ)+1:=by omega
  rw [he]
lemma dyadicBox_sum_bound (N:ℕ)(x:ℝ):
    ‖∑j:dyadicBox N,dyadicCutoff ((2:ℝ)^j.val*x)‖≤1:=by
  rw [dyadicBox_sum,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [dyadicBump.nonneg (x:=(2:ℝ)^(-(N:ℤ))*x),dyadicBump.le_one (x:=(2:ℝ)^((N:ℤ)+1)*x)],
    by linarith [dyadicBump.le_one (x:=(2:ℝ)^(-(N:ℤ))*x),dyadicBump.nonneg (x:=(2:ℝ)^((N:ℤ)+1)*x)]⟩
lemma dyadicBox_sum_eventually_one {x:ℝ}(hx:x≠0):
    ∀ᶠN:ℕ in atTop,(∑j:dyadicBox N,dyadicCutoff ((2:ℝ)^j.val*x))=1:=by
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (max |x| (2/|x|)) (by norm_num:1<(2:ℝ))
  refine Filter.eventually_atTop.2 ⟨N,fun m hm=>?_⟩
  have hp: (2:ℝ)^N≤(2:ℝ)^m:=pow_le_pow_right₀ (by norm_num) hm
  have hA:|x|≤(2:ℝ)^m:=(le_max_left _ _).trans (hN.le.trans hp)
  have hB:2/|x|≤(2:ℝ)^m:=(le_max_right _ _).trans (hN.le.trans hp)
  have h1:|((2:ℝ)^(-(m:ℤ))*x)|≤1:=by
    rw [abs_mul,abs_of_nonneg (by positivity),zpow_neg,zpow_natCast,inv_mul_eq_div,div_le_one (by positivity)]
    exact hA
  have h2:2≤|((2:ℝ)^((m:ℤ)+1)*x)|:=by
    rw [abs_mul,abs_of_nonneg (by positivity),zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_natCast,zpow_one]
    have H:2≤(2:ℝ)^m*|x|:=(div_le_iff₀ (abs_pos.mpr hx)).1 hB
    nlinarith
  rw [dyadicBox_sum,dyadicBump_one h1,dyadicBump_zero h2]
  norm_num

def rectBoxMultiplier (N:ℕ)(ξ:DSpace n):ℂ:=
  ∏i,∑j:dyadicBox N,dyadicCutoff ((2:ℝ)^j.val*ξ i)
lemma rectBoxMultiplier_bound (N:ℕ)(ξ:DSpace n):‖rectBoxMultiplier N ξ‖≤1:=by
  unfold rectBoxMultiplier
  rw [norm_prod]
  exact (Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>dyadicBox_sum_bound N (ξ i))).trans_eq (by simp)
lemma rectBoxMultiplier_measurable (N:ℕ):Measurable (@rectBoxMultiplier n N):=
  Finset.univ.measurable_prod (fun i _=> Finset.univ.measurable_sum (fun j _=>
    dyadicCutoff_smooth.continuous.measurable.comp (((measurable_pi_apply i).comp
      (EuclideanSpace.measurableEquiv (Fin (n+1))).measurable).const_mul _)))
lemma rectBoxMultiplier_eventually_one {ξ:DSpace n}(h:∀i,ξ i≠0):
    ∀ᶠN:ℕ in atTop,rectBoxMultiplier N ξ=1:=by
  have h' :∀ᶠN:ℕ in atTop,∀i:Fin (n+1), (∑j:dyadicBox N,dyadicCutoff ((2:ℝ)^j.val*ξ i))=1:=
    (Filter.eventually_all).2 (fun i=>dyadicBox_sum_eventually_one (h i))
  filter_upwards [h'] with N hN
  unfold rectBoxMultiplier
  simp_rw [hN]
  simp
lemma ae_coordinate_nonzero:∀ᵐξ:DSpace n ∂volume,∀i:Fin (n+1),ξ i≠0:=by
  apply (Filter.eventually_all).2
  intro i
  have h:=Measure.pi_eval_preimage_null (fun _:Fin (n+1)=>(volume:Measure ℝ)) (i:=i) (s:={0}) (measure_singleton (0:ℝ))
  have hE:=EuclideanSpace.volume_preserving_measurableEquiv (Fin (n+1))
  have hM:MeasurableSet ((fun x:Fin (n+1)→ℝ=>x i) ⁻¹' ({0}:Set ℝ)):=
    (measurable_pi_apply i) (measurableSet_singleton _)
  have H:=hE.measure_preimage hM.nullMeasurableSet
  rw [show (volume:Measure (Fin (n+1)→ℝ))=Measure.pi (fun _:Fin (n+1)=>(volume:Measure ℝ)) from rfl,h] at H
  exact ae_iff.2 (by simpa using H)

def ratioAct (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)(f:DSpace n→ℂ):DSpace n→ℂ:=
  𝓕⁻ (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ)
lemma ratioAct_freq_integrable (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ){f:DSpace n→ℂ}
    (hfi:Integrable f)(hF:Integrable (𝓕 f)):
    Integrable (fun ξ=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ):=by
  apply hF.bdd_mul (ratioProduct_measurable _ _ _).aestronglyMeasurable
    ⟨1,fun ξ=>ratioProduct_bound _ _ _ ξ⟩
lemma ratioAct_continuous (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ){f:DSpace n→ℂ}
    (hfi:Integrable f)(hF:Integrable (𝓕 f)):Continuous (ratioAct Γ l f):=by
  unfold ratioAct
  have hC:Continuous (𝓕 (fun ξ:DSpace n=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ)):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (ratioAct_freq_integrable Γ l hfi hF)
  rw [show (𝓕⁻ (fun ξ:DSpace n=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ))=(fun x=>𝓕 (fun ξ:DSpace n=>ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ) (-x)) from funext (Real.fourierIntegralInv_eq_fourierIntegral_neg _)]
  exact hC.comp continuous_neg
lemma ratioRectSum_freq (Γ:Finset (CoordinatePair (n+1)))(N:ℕ)(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Measurable f)(hfi:Integrable f)(ξ:DSpace n):
    𝓕 (ratioRectSum Γ (dyadicBox N) l f) ξ=
      rectBoxMultiplier N ξ*(ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ):=by
  rw [Real.fourierIntegral_eq']
  unfold ratioRectSum
  simp_rw [smul_eq_mul,Finset.mul_sum]
  rw [integral_finset_sum _ (fun j _=>?_)]
  swap
  · have hi:=ratioRect_integrable Γ (fun i=>(j i).val) l hf hfi
    apply hi.bdd_mul
    · exact (by fun_prop:Continuous (fun x:DSpace n=>cexp (↑(-2*π*⟪x,ξ⟫)*I))).aestronglyMeasurable
    · exact ⟨1,fun x=>by rw [Complex.norm_exp];simp⟩
  have he:∀j:Fin (n+1)→dyadicBox N,(∫x:DSpace n,cexp (↑(-2*π*⟪x,ξ⟫)*I)*ratioRect Γ (fun i=>(j i).val) l f x)=𝓕 (ratioRect Γ (fun i=>(j i).val) l f) ξ:=by
    intro j
    rw [Real.fourierIntegral_eq']
    rfl
  simp_rw [he,ratioRect_fourier Γ _ l hf hfi,mul_assoc,←Finset.sum_mul]
  rw [rectBoxMultiplier,Fintype.prod_sum]
lemma ratioRectSum_limit (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤M)(x:DSpace n):
    Tendsto (fun N:ℕ=>ratioRectSum Γ (dyadicBox N) l f x) atTop (𝓝 (ratioAct Γ l f x)):=by
  have he:∀N,ratioRectSum Γ (dyadicBox N) l f=
      𝓕⁻ (fun ξ=>rectBoxMultiplier N ξ*(ratioProduct (Nat.succ_pos n) Γ l ξ*𝓕 f ξ)):=by
    intro N
    have hi:Integrable (ratioRectSum Γ (dyadicBox N) l f):=integrable_finset_sum _ (fun j _=>ratioRect_integrable Γ _ l hf.measurable hfi)
    have hc:Continuous (ratioRectSum Γ (dyadicBox N) l f):=continuous_finset_sum _ (fun j _=>ratioRect_continuous Γ _ l hf hM)
    have hiF:Integrable (𝓕 (ratioRectSum Γ (dyadicBox N) l f)):=by
      rw [funext (ratioRectSum_freq Γ N l hf.measurable hfi)]
      exact (ratioAct_freq_integrable Γ l hfi hF).bdd_mul (rectBoxMultiplier_measurable N).aestronglyMeasurable
        ⟨1,fun ξ=>rectBoxMultiplier_bound N ξ⟩
    rw [←hc.fourier_inversion hi hiF,funext (ratioRectSum_freq Γ N l hf.measurable hfi)]
  simp_rw [he,ratioAct,Real.fourierIntegralInv_eq',smul_eq_mul]
  apply tendsto_integral_of_dominated_convergence (bound:=fun ξ=>‖𝓕 f ξ‖)
  · intro N
    exact ((by fun_prop:Continuous (fun ξ:DSpace n=>cexp (↑(2*π*⟪ξ,x⟫)*I))).measurable.mul
      ((rectBoxMultiplier_measurable N).mul (ratioProduct_measurable _ _ _ |>.mul (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hfi).measurable))).aestronglyMeasurable
  · exact hF.norm
  · intro N
    filter_upwards with ξ
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero,one_mul]
    exact (mul_le_mul (rectBoxMultiplier_bound N ξ)
      (mul_le_mul_of_nonneg_right (ratioProduct_bound _ _ _ ξ) (norm_nonneg _))
      (by positivity) zero_le_one).trans_eq (by simp)
  · filter_upwards [ae_coordinate_nonzero (n:=n)] with ξ hξ
    exact tendsto_const_nhds.congr' (by filter_upwards [rectBoxMultiplier_eventually_one hξ] with N hN; simp [hN])
end
end Directional
