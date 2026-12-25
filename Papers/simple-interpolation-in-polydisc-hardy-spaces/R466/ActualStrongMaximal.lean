import R466.ActualBallMaximal
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Prod

namespace R466
open Set MeasureTheory Metric Filter
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem positive_interval_power_lintegral {p R:ℝ} (hp:1<p) (hR:0≤R) :
    (∫⁻ t in Ioo 0 R, ENNReal.ofReal (t^(p-2)))=ENNReal.ofReal (R^(p-1)/(p-1)) := by
  have hpa:-1<p-2:=by linarith
  have hi:IntervalIntegrable (fun t:ℝ=>t^(p-2)) volume 0 R:=intervalIntegral.intervalIntegrable_rpow' hpa
  have hIoc:Integrable (fun t:ℝ=>t^(p-2)) (volume.restrict (Ioc 0 R)):=hi.1
  have hIoo:Integrable (fun t:ℝ=>t^(p-2)) (volume.restrict (Ioo 0 R)):=hIoc.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
  rw [←ofReal_integral_eq_lintegral_ofReal hIoo (ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht=>Real.rpow_nonneg ht.1.le _))]
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hR,integral_rpow (Or.inl hpa)]
  rw [show p-2+1=p-1 by ring,Real.zero_rpow (by linarith : p-1≠0),sub_zero]

theorem actual_truncated_tail_power {X:Type*} [MeasurableSpace X] (μ:Measure X) [SFinite μ]
    (f:X→ℝ≥0∞) (hf:Measurable f) (hft:∀ x,f x≠∞) {p:ℝ} (hp:1<p) :
    ∫⁻ t in Ioi (0:ℝ),
      (∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)*ENNReal.ofReal (t^(p-2))
      =(∫⁻ x,(f x)^p ∂μ)/ENNReal.ofReal (p-1) := by
  let g:X×ℝ→ℝ≥0∞:=fun z=>if ENNReal.ofReal z.2<f z.1 then f z.1*ENNReal.ofReal (z.2^(p-2)) else 0
  have hg:Measurable g := Measurable.ite (measurableSet_lt (measurable_snd.ennreal_ofReal) (hf.comp measurable_fst))
    ((hf.comp measurable_fst).mul ((measurable_snd.pow_const _).ennreal_ofReal)) measurable_const
  have Houter:∀ t:ℝ,(∫⁻ x,g (x,t) ∂μ)=
      (∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)*ENNReal.ofReal (t^(p-2)) := by
    intro t
    rw [←lintegral_mul_const _ hf,←lintegral_indicator (measurableSet_lt measurable_const hf)]
    apply lintegral_congr
    intro x
    by_cases h:ENNReal.ofReal t<f x <;> simp [g,h]
  have Hinner:∀ x:X,(∫⁻ t in Ioi (0:ℝ),g (x,t))=
      f x*ENNReal.ofReal ((f x).toReal^(p-1)/(p-1)) := by
    intro x
    have hfx:ENNReal.ofReal (f x).toReal=f x:=ENNReal.ofReal_toReal (hft x)
    have H : (∫⁻ t in Ioi (0:ℝ),g (x,t))=∫⁻ t in Ioo 0 (f x).toReal, f x*ENNReal.ofReal (t^(p-2)) := by
      have hmeas:MeasurableSet {t:ℝ|ENNReal.ofReal t<f x}:=measurableSet_lt measurable_id.ennreal_ofReal measurable_const
      -- Indicator over the positive real line; endpoints are immaterial.
      change (∫⁻ t in Ioi (0:ℝ), {t:ℝ|ENNReal.ofReal t<f x}.indicator (fun t=>f x*ENNReal.ofReal (t^(p-2))) t) = _
      rw [lintegral_indicator hmeas,Measure.restrict_restrict hmeas]
      have hset: {t:ℝ|ENNReal.ofReal t<f x} ∩ Ioi (0:ℝ)=Ioo 0 (f x).toReal := by
        ext t
        constructor
        · rintro ⟨ht,ht'⟩
          have ht0:0<t:=ht'
          have ht1 : ENNReal.ofReal t<f x:=ht
          rw [←hfx,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le] at ht1
          exact ⟨ht0,ht1⟩
        · rintro ⟨ht,ht'⟩
          refine ⟨?_,ht⟩
          change ENNReal.ofReal t<f x
          rw [←hfx,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show 0≤t from ht.le)]
          exact ht'
      rw [hset]
    rw [H,lintegral_const_mul _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-2))) from (measurable_id.pow_const _).ennreal_ofReal),positive_interval_power_lintegral hp ENNReal.toReal_nonneg]
  calc
    _=(∫⁻ t in Ioi (0:ℝ),∫⁻ x,g (x,t) ∂μ):=by simp only [Houter]
    _=(∫⁻ x, (∫⁻ t in Ioi (0:ℝ),g (x,t)) ∂μ):=lintegral_lintegral_swap (f:=fun t x=>g (x,t)) (hg.comp measurable_swap).aemeasurable
    _=∫⁻ x,f x*ENNReal.ofReal ((f x).toReal^(p-1)/(p-1)) ∂μ:=by simp only [Hinner]
    _=∫⁻ x,(f x)^p/ENNReal.ofReal (p-1) ∂μ:=by
      apply lintegral_congr
      intro x
      have hfx:ENNReal.ofReal (f x).toReal=f x:=ENNReal.ofReal_toReal (hft x)
      calc
        f x * ENNReal.ofReal ((f x).toReal^(p-1)/(p-1))
            =ENNReal.ofReal ((f x).toReal*((f x).toReal^(p-1)/(p-1))) := by
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,hfx]
        _=ENNReal.ofReal ((f x).toReal^p/(p-1)):=by
          congr 1
          rw [←mul_div_assoc,mul_comm (f x).toReal ((f x).toReal^(p-1)),←Real.rpow_add_one' ENNReal.toReal_nonneg (by linarith : p-1+1≠0),show p-1+1=p by ring]
        _=_:=by rw [ENNReal.ofReal_div_of_pos (by linarith : 0<p-1),←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith : 0≤p),hfx]
    _=_:=by simp only [div_eq_mul_inv]; exact lintegral_mul_const _ (hf.pow_const p)

/-- Strong p bound for the actual countable-ball maximal operator of bounded inputs.
No maximal inequality is assumed. -/
theorem countableBallMax_strong_bounded {X ι:Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Countable ι] (μ:Measure X) [SFinite μ] (C:ℝ≥0∞)
    (hC:∀ x r,0≤r→μ (closedBall x (4*r))≤C*μ (closedBall x r))
    (c:ι→X) (r:ι→ℝ) (hr:∀ i,0≤r i)
    (hμ0:∀ i, μ (closedBall (c i) (r i))≠0) (hμt:∀ i, μ (closedBall (c i) (r i))≠∞)
    (f:X→ℝ≥0∞) (hf:Measurable f) (K:ℝ≥0∞) (hK:K≠∞) (hfK:∀ x,f x≤K)
    {p:ℝ} (hp:1<p) :
    (∫⁻ x,(countableBallMax μ c r f x)^p ∂μ) ≤
      ENNReal.ofReal (2^p)*(ENNReal.ofReal p*C)*
        ((∫⁻ x,(f x)^p ∂μ)/ENNReal.ofReal (p-1)) := by
  let m:=countableBallMax μ c r f
  have hm:Measurable m:=countableBallMax_measurable μ c r f
  have hmt:∀ x,m x≠∞:=fun x=>ne_top_of_le_ne_top hK (countableBallMax_bound μ c r hμ0 hμt f K hfK x)
  let g:X→ℝ:=fun x=>(m x).toReal/2
  have hg:Measurable g:=hm.ennreal_toReal.div_const _
  have hgn:∀ x,0≤g x:=fun x=>div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have H:∀ t:ℝ,0<t→μ {x|t<g x}*ENNReal.ofReal (t^(p-1))≤
      C*((∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)*ENNReal.ofReal (t^(p-2))) := by
    intro t ht
    let E:={x|ENNReal.ofReal t<f x}
    have hE:MeasurableSet E:=measurableSet_lt measurable_const hf
    have hsub:{x|t<g x}⊆{x|ENNReal.ofReal t<countableBallMax μ c r (E.indicator f) x}:=by
      apply Set.Subset.trans ?_ (countableBallMax_truncated_level μ c r hμ0 hμt f hf _)
      intro x hx
      change t<(m x).toReal/2 at hx
      change ENNReal.ofReal t+ENNReal.ofReal t<m x
      rw [←ENNReal.ofReal_add ht.le ht.le,←ENNReal.ofReal_toReal (hmt x),ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg ht.le ht.le)]
      linarith
    have H':ENNReal.ofReal t*μ {x|t<g x}≤C*∫⁻ x in E,f x ∂μ:=by
      rw [←lintegral_indicator hE]
      exact (mul_le_mul_left' (measure_mono hsub) _).trans
        (countableBallMax_weak μ C hC c r hr hμ0 hμt (E.indicator f) _)
    have Hpow:ENNReal.ofReal t*ENNReal.ofReal (t^(p-2))=ENNReal.ofReal (t^(p-1)):=by
      rw [←ENNReal.ofReal_mul ht.le,mul_comm t _,←Real.rpow_add_one ht.ne',show p-2+1=p-1 by ring]
    calc
      _=(ENNReal.ofReal t*μ {x|t<g x})*ENNReal.ofReal (t^(p-2)):=by rw [mul_comm (ENNReal.ofReal t),mul_assoc,Hpow]
      _≤(C*(∫⁻ x in E,f x ∂μ))*ENNReal.ofReal (t^(p-2)):=mul_le_mul_right' H' _
      _=_:=by rw [mul_assoc]
  have Hinteg:(∫⁻ t in Ioi (0:ℝ),μ {x|t<g x}*ENNReal.ofReal (t^(p-1))) ≤
      C*((∫⁻ x,(f x)^p ∂μ)/ENNReal.ofReal (p-1)) := by
    have hTail:Measurable (fun t:ℝ=>(∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)*ENNReal.ofReal (t^(p-2))):=by
      have hg':Measurable (fun z:ℝ×X=>if ENNReal.ofReal z.1<f z.2 then f z.2 else 0):=
        Measurable.ite (measurableSet_lt measurable_fst.ennreal_ofReal (hf.comp measurable_snd)) (hf.comp measurable_snd) measurable_const
      have hT:Measurable (fun t:ℝ=>(∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)):=by
        have he:∀ t:ℝ,(∫⁻ x in {x|ENNReal.ofReal t<f x},f x ∂μ)=(∫⁻ x,if ENNReal.ofReal t<f x then f x else 0 ∂μ):=by
          intro t
          rw [←lintegral_indicator (measurableSet_lt measurable_const hf)]
          rfl
        simp only [he]
        exact hg'.lintegral_prod_right
      exact hT.mul ((measurable_id.pow_const _).ennreal_ofReal)
    rw [←actual_truncated_tail_power μ f hf (fun x=>ne_top_of_le_ne_top hK (hfK x)) hp,←lintegral_const_mul C hTail]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact H t ht
  have Hg:(∫⁻ x,ENNReal.ofReal (g x^p) ∂μ)≤ENNReal.ofReal p*C*
      ((∫⁻ x,(f x)^p ∂μ)/ENNReal.ofReal (p-1)) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hgn) hg.aemeasurable (by linarith : 0<p),mul_assoc]
    exact mul_le_mul_left' Hinteg _
  have hidentity:∀ x,m x^p=ENNReal.ofReal (2^p)*ENNReal.ofReal (g x^p):=by
    intro x
    have h2:(2:ℝ)*g x=(m x).toReal:=by simp [g]; ring
    calc
      _=ENNReal.ofReal ((m x).toReal^p):=by rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith : 0≤p),ENNReal.ofReal_toReal (hmt x)]
      _=ENNReal.ofReal ((2*g x)^p):=by rw [h2]
      _=_:=by rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (hgn x),ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  change (∫⁻ x,m x^p ∂μ)≤_
  simp only [hidentity]
  rw [lintegral_const_mul _ (show Measurable (fun x=>ENNReal.ofReal (g x^p)) from (hg.pow_const _).ennreal_ofReal),mul_assoc]
  exact mul_le_mul_left' Hg _
end
end R466
