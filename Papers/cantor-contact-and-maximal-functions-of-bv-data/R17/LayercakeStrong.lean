import R17.Foundations
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Prod

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {X₀:Type*} [MeasurableSpace X₀] {μ:Measure X₀} [SFinite μ]

lemma power_layercake {f:X₀→ℝ} (hf:Measurable f) (hfn:∀x,0≤f x)
    {p:ℝ} (hp:1<p):
    (∫⁻ x,ENNReal.ofReal (f x^p) ∂μ)=
      ∫⁻ t in Ioi (0:ℝ), μ {x|t<f x}*ENNReal.ofReal (p*t^(p-1)) ∂volume := by
  have hfI : ∀t:ℝ,0<t→IntervalIntegrable (fun x:ℝ=>p*x^(p-1)) volume 0 t :=
    fun t ht=>(intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=t)
      (by linarith : -1<p-1)).const_mul p
  have hfN : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),0≤p*t^(p-1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (by linarith) (Real.rpow_nonneg ht.le _)
  have H:=lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hfn)
    hf.aemeasurable hfI hfN
  have he (x:X₀) : intervalIntegral (fun t:ℝ=>p*t^(p-1)) 0 (f x) volume=f x^p:=by
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1<p-1))]
    have hz:p-1+1=p:=by ring
    rw [hz,Real.zero_rpow (by linarith:p≠0),sub_zero]
    field_simp [show p≠0 by linarith]
  simpa only [he] using H

lemma truncated_power_integral {p a:ℝ} (hp:1<p) (ha:0≤a) :
    (∫⁻ t in Set.Ioc 0 a,ENNReal.ofReal (t^(p-2)) ∂volume)=
      ENNReal.ofReal (a^(p-1)/(p-1)) := by
  have hI:= (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=a)
    (by linarith : -1<p-2)).1
  have hN:∀ᵐ t ∂(volume:Measure ℝ).restrict (Set.Ioc 0 a),0≤t^(p-2):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [←ofReal_integral_eq_lintegral_ofReal hI hN,
    ←intervalIntegral.integral_of_le ha,integral_rpow (Or.inl (by linarith:-1<p-2))]
  rw [show p-2+1=p-1 by ring,Real.zero_rpow (by linarith:p-1≠0),sub_zero]

/-- Actual strong L^p receiver for a weak tail bound after truncation.
The proof is on literal measures via layer cake and Tonelli, all
exponents and constants explicit, including p→1+. -/
theorem strong_from_truncated_tail {f G:X₀→ℝ}
    (hf:Measurable f) (hg:Measurable G) (hfn:∀x,0≤f x) (hgn:∀x,0≤G x)
    {p C:ℝ} (hp:1<p) (hC:0≤C)
    (hTail:∀t:ℝ,0<t→μ {x|t<G x}≤
      ENNReal.ofReal (C/t)*(∫⁻x in {x|t/2<f x},ENNReal.ofReal (f x) ∂μ)):
    (∫⁻x,ENNReal.ofReal (G x^p) ∂μ)≤
      ENNReal.ofReal (C*p*(2:ℝ)^(p-1)/(p-1))*
        ∫⁻x,ENNReal.ofReal (f x^p) ∂μ := by
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  have hpp:0<p:=by linarith
  let A:ℝ→X₀→ℝ≥0∞:=fun t x=>({x:X₀|t/2<f x}).indicator
    (fun x=>ENNReal.ofReal (f x)*ENNReal.ofReal (t^(p-2))) x
  have hAm : Measurable (Function.uncurry A) := by
    have hS : MeasurableSet {q:ℝ×X₀|q.1/2<f q.2}:=
      measurableSet_lt (measurable_fst.div_const 2) (hf.comp measurable_snd)
    exact (((hf.comp measurable_snd).ennreal_ofReal.mul
      ((measurable_fst.pow_const (p-2)).ennreal_ofReal)).indicator hS)
  rw [power_layercake hg hgn hp]
  have hbound : (∫⁻ t,μ {x:X₀|t<G x}*ENNReal.ofReal (p*t^(p-1)) ∂ν)≤
      ∫⁻t,ENNReal.ofReal (C*p)*(∫⁻x,A t x ∂μ) ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0:0<t:=ht
    refine mul_le_mul_right' (hTail t ht0) _ |>.trans_eq ?_
    have he: (C/t)*(p*t^(p-1))=C*p*t^(p-2):=by
      have h := Real.rpow_sub ht0 (p-1) 1
      rw [Real.rpow_one] at h
      rw [show p-1-1=p-2 by ring] at h
      rw [h]
      field_simp
      ring
    have hAint : (∫⁻x,A t x ∂μ)=
        (∫⁻x in {x|t/2<f x},ENNReal.ofReal (f x) ∂μ)*ENNReal.ofReal (t^(p-2)) := by
      unfold A
      rw [lintegral_indicator (measurableSet_lt measurable_const hf),
        lintegral_mul_const _ hf.ennreal_ofReal]
    rw [hAint]
    have h1:ENNReal.ofReal (C/t)*ENNReal.ofReal (p*t^(p-1))=
        ENNReal.ofReal (C*p)*ENNReal.ofReal (t^(p-2)):=by
      rw [←ENNReal.ofReal_mul (div_nonneg hC ht0.le),he,
        ENNReal.ofReal_mul (mul_nonneg hC hpp.le)]
    calc
      _ = (ENNReal.ofReal (C/t)*ENNReal.ofReal (p*t^(p-1)))*
            (∫⁻x in {x|t/2<f x},ENNReal.ofReal (f x) ∂μ) := by ac_rfl
      _ = _ := by rw [h1];ac_rfl
  refine hbound.trans_eq ?_
  rw [lintegral_const_mul _ hAm.lintegral_prod_right,
      lintegral_lintegral_swap hAm.aemeasurable]
  have he (x:X₀):(∫⁻ t,A t x ∂ν)=
      ENNReal.ofReal ((2:ℝ)^(p-1)/(p-1))*ENNReal.ofReal (f x^p) := by
    have hEq : (fun t:ℝ=>A t x)=
        fun t=>ENNReal.ofReal (f x)*({t:ℝ|t/2<f x}).indicator
          (fun t=>ENNReal.ofReal (t^(p-2))) t := by
      funext t
      by_cases ht:t/2<f x
      · simp [A,ht]
      · simp [A,ht]
    have hmeas : Measurable (fun t:ℝ=>({t:ℝ|t/2<f x}).indicator
        (fun t=>ENNReal.ofReal (t^(p-2))) t) :=
      ((measurable_id.pow_const (p-2)).ennreal_ofReal.indicator
        (measurableSet_lt (measurable_id.div_const (2:ℝ)) measurable_const) : _)
    rw [hEq,lintegral_const_mul _ hmeas]
    have hSet : MeasurableSet {t:ℝ|t/2<f x}:=measurableSet_lt (measurable_id.div_const (2:ℝ)) measurable_const
    rw [lintegral_indicator hSet]
    have hs : {t:ℝ|t/2<f x} ∩ Ioi 0=Set.Ioo 0 (2*f x) := by
      ext t
      simp only [mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    rw [show ν.restrict {t:ℝ|t/2<f x}=volume.restrict (Set.Ioo 0 (2*f x)) by
      unfold ν;rw [Measure.restrict_restrict hSet,hs]]
    rw [restrict_Ioo_eq_restrict_Ioc, truncated_power_integral hp (mul_nonneg (by norm_num) (hfn x))]
    have hreal : f x*((2*f x)^(p-1)/(p-1))=(2:ℝ)^(p-1)/(p-1)*f x^p := by
      by_cases hz:f x=0
      · simp [hz,Real.zero_rpow (by linarith:p≠0)]
      · have hfp:0<f x:=lt_of_le_of_ne (hfn x) (Ne.symm hz)
        rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) (hfn x)]
        have he' := Real.rpow_add hfp (1:ℝ) (p-1)
        rw [Real.rpow_one,show 1+(p-1)=p by ring] at he'
        calc
          _ = ((2:ℝ)^(p-1)/(p-1))*(f x*f x^(p-1)) := by ring
          _ = _ := by rw [he']
    rw [←ENNReal.ofReal_mul (hfn x),hreal,
      ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith))]
  simp_rw [he]
  rw [lintegral_const_mul _ ((hf.pow_const _).ennreal_ofReal),←mul_assoc,
    ←ENNReal.ofReal_mul (mul_nonneg hC hpp.le)]
  congr 1
  ring

end
end R17
