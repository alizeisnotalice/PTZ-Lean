import Caloric.ActualFreeReturnTail
import Caloric.ActualRayLaplaceLaw

/-! The lower construction's genuine early absorption bound:
the exact point-hitting Laplace transform yields exp(-32) at
elapsed 1/128 from distance one. No discretization or Gaussian
tail approximation. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1300000

theorem actualPointTimeLaw_Iic (x:Spatial 1)(z:SpaceTime 1)(t:ℝ≥0):
    wienerMeasure 1 {p|pointReturnTime x z p≤(t:ℝ≥0∞)}=pointTimeLaw x z (Iic (t:ℝ)):=by
  let T:=pointReturnTime x z
  have hT:Measurable T:=exitTime_measurable (c:=.forward) (pointReturnDomain_open x) z
  let F(p:SpatialPath 1):=(T p).toReal
  have hF:Measurable F:=ENNReal.measurable_toReal.comp hT
  change _=Measure.map F ((wienerMeasure 1).restrict {p|T p≠⊤}) (Iic (t:ℝ))
  rw [Measure.map_apply hF measurableSet_Iic,Measure.restrict_apply (hF measurableSet_Iic)]
  congr 1
  ext p
  change T p≤(t:ℝ≥0∞)↔(T p).toReal≤(t:ℝ)∧T p≠⊤
  constructor
  · intro h
    have hF:=ne_top_of_le_ne_top ENNReal.coe_ne_top h
    exact ⟨by simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top h,hF⟩
  · rintro ⟨h,hF⟩
    exact (ENNReal.toReal_le_toReal hF ENNReal.coe_ne_top).1 (by simpa only [ENNReal.coe_toReal] using h)

theorem actualPointTimeLaw_unit_early (x:Spatial 1)(z:SpaceTime 1)(hDist:z.1 0-x 0=1):
    wienerMeasure 1 {p|pointReturnTime x z p≤((1/128:ℝ≥0):ℝ≥0∞)}≤ENNReal.ofReal (exp (-32)):=by
  have hR:x 0<z.1 0:=by linarith
  rw [actualPointTimeLaw_Iic,pointTimeLaw_right hR,hDist]
  let μ:=rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) 1
  letI:IsProbabilityMeasure μ:=⟨actual_ray_hit_mass_one (wienerLaw_actual 1) (0:Fin 1) (by norm_num)⟩
  let f(t:ℝ):ℝ:=exp (-t/((1/64:ℝ)^2))
  have hf:Measurable f:=by unfold f;fun_prop
  have hNon:∀ᵐ t∂μ,0≤t:=by
    unfold μ rayHitTimeLaw
    have hT:Measurable (fun p:SpatialPath 1=>(exitTime .forward (rayDomain (0:Fin 1) 1) (rayPole 1) p).toReal):=
      ENNReal.measurable_toReal.comp (exitTime_measurable (rayDomain_open _ _) _)
    exact (ae_map_iff hT.aemeasurable measurableSet_Ici).2
      (ae_of_all _ fun p=>ENNReal.toReal_nonneg)
  have hInt:Integrable f μ:=Integrable.of_bound hf.aestronglyMeasurable 1 (hNon.mono fun t ht=>by
    rw [show ‖f t‖=f t from Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _)))
  have hLap:(∫t,f t∂μ)=exp (-64):=by
    have h:=actual_ray_Laplace (wienerLaw_actual 1) (0:Fin 1) (b:=1) (H:=1/64) (by norm_num) (by norm_num)
    change (∫t,f t∂μ)=_ at h
    convert h using 1 <;> norm_num
  let E:=Iic (1/128:ℝ)
  have hM:MeasurableSet E:=measurableSet_Iic
  have hIntLow:IntegrableOn (fun _:ℝ=>exp (-32)) E μ:=integrable_const _
  have hLower:(∫t in E,exp (-32) ∂μ)≤(∫t in E,f t∂μ):=by
    apply setIntegral_mono_on hIntLow hInt.integrableOn hM
    intro t ht
    apply exp_le_exp.mpr
    change (-32:ℝ)≤-t/(1/64)^2
    change t≤1/128 at ht
    norm_num <;> linarith
  have hUpper:=setIntegral_le_integral (s:=E) hInt (ae_of_all _ fun t=>(exp_pos _).le)
  rw [hLap] at hUpper
  have hProd:(μ E).toReal*exp (-32)≤exp (-64):=by
    have h:=hLower.trans hUpper
    rwa [setIntegral_const,smul_eq_mul,measureReal_def] at h
  have hExp:exp (-64)=exp (-32)*exp (-32):=by rw [←exp_add];norm_num
  have hReal:(μ E).toReal≤exp (-32):=by
    apply (mul_le_mul_iff_left₀ (exp_pos (-32))).1
    rw [←hExp]
    simpa only [mul_comm] using hProd
  change μ (Iic ((1/128:ℝ≥0):ℝ))≤_
  have hEq:(μ (Iic ((1/128:ℝ≥0):ℝ))).toReal=(μ E).toReal:=by norm_num [E]
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (hEq.trans_le hReal)

theorem actual_lower_exp_small:ENNReal.ofReal (exp (-32))<(1/65536:ℝ≥0∞):=by
  have hOne:2<exp (1:ℝ):=by
    have h:=Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)
    norm_num at h
    exact h
  have hPow:(2:ℝ)^32<(exp 1)^32:=pow_lt_pow_left₀ hOne (by norm_num) (by norm_num)
  rw [←Real.exp_nat_mul] at hPow
  have hPos:0<exp (32:ℝ):=exp_pos _
  norm_num at hPow
  have hSmall:exp (-32)<(1/65536:ℝ):=by
    rw [Real.exp_neg,←one_div]
    apply (div_lt_iff₀ hPos).2
    linarith
  have he:= (ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(1/65536:ℝ))).2 hSmall
  simpa [ENNReal.ofReal_div_of_pos] using he

end Caloric.Actual
