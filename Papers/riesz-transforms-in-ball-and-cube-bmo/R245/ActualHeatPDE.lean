import R245.ActualCore
import R245.ActualP2Complete
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def heatD2K {d:ℕ} (t:ℝ) (i:Fin d) (x y:HeatSpace d) : ℝ :=
  ((y i-x i)^2/(4*t^2)-1/(2*t))*heatKernel d t x y

def heatDtK {d:ℕ} (t:ℝ) (x y:HeatSpace d) : ℝ :=
  (-(d:ℝ)/(2*t)+radiusSq (y-x)/(4*t^2))*heatKernel d t x y

lemma heatDK_coord_deriv {d:ℕ} (t:ℝ) (ht:0<t) (x y:HeatSpace d) (i:Fin d) (h:ℝ) :
    HasDerivAt (fun h=>heatDK t i (coordLine x i h) y)
      (heatD2K t i (coordLine x i h) y) h := by
  unfold heatDK heatD2K
  simp_rw [coordLine_same]
  have hA : HasDerivAt (fun h:ℝ=>(y i-(x i+h))/(2*t)) (-1/(2*t)) h := by
    convert ((hasDerivAt_const h (y i)).sub ((hasDerivAt_const h (x i)).add (hasDerivAt_id h))).div_const (2*t) using 1 <;> simp
  have H := hA.mul (heatKernel_coord_deriv t ht x y i h)
  convert H using 1
  field_simp [ne_of_gt ht]
  ring

lemma heatKernel_time_deriv {d:ℕ} (t:ℝ) (ht:0<t) (x y:HeatSpace d) :
    HasDerivAt (fun t=>heatKernel d t x y) (heatDtK t x y) t := by
  have H := (heatKernel_twotime_deriv (t/2) (by positivity) x y).comp t ((hasDerivAt_id t).div_const 2)
  unfold heatDtK
  convert H using 1
  · funext z
    simp [show 2*(z/2)=z by ring]
  · simp only [id_eq,show 2*(t/2)=t by ring]
    field_simp [ne_of_gt ht]
    ring

lemma heatKernel_laplacian_eq_time {d:ℕ} (t:ℝ) (x y:HeatSpace d) :
    ∑ i,heatD2K t i x y=heatDtK t x y := by
  unfold heatD2K heatDtK radiusSq
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div]
  simp only [Pi.sub_apply]
  ring

lemma heatD2K_bound {d:ℕ} (t:ℝ) (ht:0<t) (x y:HeatSpace d) (i:Fin d) :
    |heatD2K t i x y|≤heatPref d t*(3/(2*t)) := by
  unfold heatD2K
  rw [abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _)]
  have hA : |(y i-x i)^2/(4*t^2)-1/(2*t)| ≤ (y i-x i)^2/(4*t^2)+1/(2*t) := by
    calc
      _ ≤ |(y i-x i)^2/(4*t^2)|+|1/(2*t)| := by simpa [sub_eq_add_neg,abs_neg] using abs_add_le ((y i-x i)^2/(4*t^2)) (-(1/(2*t)))
      _ = _ := by rw [abs_of_nonneg (by positivity : 0≤(y i-x i)^2/(4*t^2)),abs_of_nonneg (by positivity : 0≤1/(2*t))]
  have hR := radiusSq_nonneg (y-x)
  have hcoord := coord_sq_le_radius (y-x) i
  have hR' : (y i-x i)^2≤radiusSq (y-x):=hcoord
  have hExp : Real.exp (-radiusSq (y-x)/(4*t))≤1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR) (by positivity))
  have he : radiusSq (y-x)/(4*t)≤Real.exp (radiusSq (y-x)/(4*t)) :=
    (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans (Real.add_one_le_exp _)
  have hh:=mul_le_mul_of_nonneg_right he (Real.exp_pos (-radiusSq (y-x)/(4*t))).le
  rw [← Real.exp_add,show radiusSq (y-x)/(4*t)+(-radiusSq (y-x)/(4*t))=0 by ring,Real.exp_zero] at hh
  have hco : (y i-x i)^2/(4*t^2)*Real.exp (-radiusSq (y-x)/(4*t))≤1/t := by
    have hr : (y i-x i)^2/(4*t)≤radiusSq (y-x)/(4*t) :=
      div_le_div_of_nonneg_right hR' (by positivity)
    have H := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans hh) (by positivity : 0≤1/t)
    have he' : ((y i-x i)^2/(4*t))*Real.exp (-radiusSq (y-x)/(4*t))*(1/t)=
      (y i-x i)^2/(4*t^2)*Real.exp (-radiusSq (y-x)/(4*t)) := by
      rw [mul_right_comm]
      congr 1
      field_simp [ne_of_gt ht] <;> ring <;> simp
    rwa [he',one_mul] at H
  calc
    _ ≤ ((y i-x i)^2/(4*t^2)+1/(2*t))*heatKernel d t x y :=
      mul_le_mul_of_nonneg_right hA (heatKernel_nonneg _ _ _)
    _ = heatPref d t*((y i-x i)^2/(4*t^2)*Real.exp (-radiusSq (y-x)/(4*t))+
          (1/(2*t))*Real.exp (-radiusSq (y-x)/(4*t))) := by rw [heatKernel_exp _ _ _ ht]; unfold heatPref; ring
    _ ≤ heatPref d t*(1/t+1/(2*t)) :=
      mul_le_mul_of_nonneg_left (add_le_add hco (mul_le_of_le_one_right (by positivity) hExp)) (heatPref_pos d ht).le
    _ = _ := by ring

def heatD2 {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (i:Fin d) (x:HeatSpace d) : ℂ :=
  ∫ y,(heatD2K t i x y:ℂ)*f y

def heatDt {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℂ :=
  ∫ y,(heatDtK t x y:ℂ)*f y

theorem heatGrad_second_deriv {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ}
    (hf:Integrable f) (x:HeatSpace d) (i:Fin d) :
    HasDerivAt (fun h=>heatGrad t f i (coordLine x i h)) (heatD2 t f i x) 0 := by
  let B:=heatPref d t*(3/(2*t))
  let F : ℝ→HeatSpace d→ℂ := fun h y=>(heatDK t i (coordLine x i h) y:ℂ)*f y
  let F' : ℝ→HeatSpace d→ℂ := fun h y=>(heatD2K t i (coordLine x i h) y:ℂ)*f y
  have hK (h:ℝ) : Measurable (heatDK t i (coordLine x i h)) := by unfold heatDK heatKernel heat1; fun_prop
  have hK' (h:ℝ) : Measurable (heatD2K t i (coordLine x i h)) := by unfold heatD2K heatKernel heat1; fun_prop
  have hFm (h:ℝ) : AEStronglyMeasurable (F h) := ((Complex.continuous_ofReal.measurable.comp (hK h)).aestronglyMeasurable).mul hf.aestronglyMeasurable
  have hF'm (h:ℝ) : AEStronglyMeasurable (F' h) := ((Complex.continuous_ofReal.measurable.comp (hK' h)).aestronglyMeasurable).mul hf.aestronglyMeasurable
  have hFi : Integrable (F 0) := by
    apply (hf.norm.const_mul (heatPref d t*((1+4*t)/(2*t)))).mono' (hFm 0)
    filter_upwards with y
    dsimp [F,heatDK]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (heatKernel_coord_bound t ht _ _ _) (norm_nonneg _)
  have hB : ∀ᵐ y:HeatSpace d ∂volume,∀ h∈Metric.ball (0:ℝ) 1,‖F' h y‖≤B*‖f y‖ := by
    filter_upwards with y h _
    dsimp [F']
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (heatD2K_bound t ht _ _ _) (norm_nonneg _)
  have hD : ∀ᵐ y:HeatSpace d ∂volume,∀ h∈Metric.ball (0:ℝ) 1,HasDerivAt (fun h=>F h y) (F' h y) h := by
    filter_upwards with y h _
    exact ((heatDK_coord_deriv t ht x y i h).ofReal_comp).mul_const (f y)
  obtain ⟨_,h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (x₀:=0)
    (bound:=fun y=>B*‖f y‖) zero_lt_one (Eventually.of_forall hFm) hFi (hF'm 0) hB (hf.norm.const_mul B) hD
  convert h using 1
  simp [heatD2,F']

lemma heatD2_integrable {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ} (hf:Integrable f)
    (i:Fin d) (x:HeatSpace d) : Integrable (fun y=>(heatD2K t i x y:ℂ)*f y) := by
  have hm : Measurable (heatD2K t i x) := by unfold heatD2K heatKernel heat1; fun_prop
  apply (hf.norm.const_mul (heatPref d t*(3/(2*t)))).mono'
    ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with y
  change ‖(heatD2K t i x y:ℂ)*f y‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (heatD2K_bound t ht _ _ _) (norm_nonneg _)

theorem heatDt_eq_laplacian {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ} (hf:Integrable f) (x:HeatSpace d) :
    heatDt t f x=∑ i,heatD2 t f i x := by
  unfold heatDt heatD2
  rw [← integral_finset_sum _ (fun i _=>heatD2_integrable t ht hf i x)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← Finset.sum_mul,← Complex.ofReal_sum,heatKernel_laplacian_eq_time]

lemma heatDt_bound {d:ℕ} (t:ℝ) (ht:0<t) (x y:HeatSpace d) :
    |heatDtK t x y|≤(d:ℝ)*(heatPref d t*(3/(2*t))) := by
  rw [← heatKernel_laplacian_eq_time]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    have h := Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin d)))=>heatD2K_bound t ht x y i)
    simpa [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul] using h)

def heatDtEnvelope (d:ℕ) (t:ℝ) : ℝ := (d:ℝ)*(heatPref d t*(3/(2*t)))
lemma heatDtEnvelope_continuousOn (d:ℕ) : ContinuousOn (heatDtEnvelope d) (Ioi 0) := by
  unfold heatDtEnvelope heatPref
  apply continuousOn_const.mul
  apply ContinuousOn.mul
  · apply ContinuousOn.rpow_const (by fun_prop)
    intro t ht; left; have :0<t:=ht; positivity
  · apply continuousOn_const.div (by fun_prop)
    intro t ht; have :0<t:=ht; positivity

/-- Actual heat PDE ∂_t P_t f = ∑ coordinate second derivatives on all
positive times for every integrable complex datum. -/
theorem heatP_time_deriv {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ}
    (hf:Integrable f) (x:HeatSpace d) :
    HasDerivAt (fun t=>heatP t f x) (heatDt t f x) t := by
  let F : ℝ→HeatSpace d→ℂ := fun t y=>(heatKernel d t x y:ℂ)*f y
  let F' : ℝ→HeatSpace d→ℂ := fun t y=>(heatDtK t x y:ℂ)*f y
  have hK (s:ℝ) : Measurable (heatKernel d s x) := by unfold heatKernel heat1; fun_prop
  have hK' (s:ℝ) : Measurable (heatDtK s x) := by unfold heatDtK heatKernel heat1 radiusSq; fun_prop
  have hFm (s:ℝ) : AEStronglyMeasurable (F s) := ((Complex.continuous_ofReal.measurable.comp (hK s)).aestronglyMeasurable).mul hf.aestronglyMeasurable
  have hF'm (s:ℝ) : AEStronglyMeasurable (F' s) := ((Complex.continuous_ofReal.measurable.comp (hK' s)).aestronglyMeasurable).mul hf.aestronglyMeasurable
  have hFi : Integrable (F t) := by
    apply (hf.norm.const_mul (heatPref d t)).mono' (hFm t)
    filter_upwards with y
    dsimp [F]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (heatKernel_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right (heatKernel_upper t ht _ _) (norm_nonneg _)
  have hC : ContinuousOn (heatDtEnvelope d) (Icc (t/2) (3*t/2)) :=
    (heatDtEnvelope_continuousOn d).mono (fun s hs=>lt_of_lt_of_le (by positivity : 0<t/2) hs.1)
  obtain ⟨B,hB⟩:=isCompact_Icc.bddAbove_image hC
  have hball (s:ℝ) (hs:s∈Metric.ball t (t/2)) : s∈Icc (t/2) (3*t/2) := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hbound : ∀ᵐ y:HeatSpace d ∂volume,∀ s∈Metric.ball t (t/2),‖F' s y‖≤B*‖f y‖ := by
    filter_upwards with y s hs
    have hsp : 0<s := lt_of_lt_of_le (by positivity : 0<t/2) (hball s hs).1
    dsimp [F']
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((heatDt_bound s hsp _ _).trans (hB ⟨s,hball s hs,rfl⟩)) (norm_nonneg _)
  have hD : ∀ᵐ y:HeatSpace d ∂volume,∀ s∈Metric.ball t (t/2),HasDerivAt (fun s=>F s y) (F' s y) s := by
    filter_upwards with y s hs
    have hsp : 0<s := lt_of_lt_of_le (by positivity : 0<t/2) (hball s hs).1
    exact ((heatKernel_time_deriv s hsp x y).ofReal_comp).mul_const _
  obtain ⟨_,h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (x₀:=t)
    (bound:=fun y=>B*‖f y‖) (by positivity : 0<t/2) (Eventually.of_forall hFm) hFi (hF'm t) hbound (hf.norm.const_mul B) hD
  have he : (fun s=>heatP s f x)=ᶠ[𝓝 t](fun s=>∫ y,F s y) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [heatP,ne_of_gt (show 0<s from hs),F]
  exact h.congr_of_eventuallyEq he

end
end R245
