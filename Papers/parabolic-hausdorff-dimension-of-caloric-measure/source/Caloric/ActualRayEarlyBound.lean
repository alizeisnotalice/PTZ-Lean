import Caloric.ActualPointEarlyLaplace

/-! Exact Chernoff estimate from the proved physical point-hit
Laplace law: exp(−b²/(4t)). Works for all positive distances
and time horizons, no continuous-time maximal theorem assumed.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1300000

theorem actualRayEarly_laplace_bound {b t H:ℝ}(hb:0<b)(ht:0<t)(hH:0<H):
    rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) b (Iic t)≤
      ENNReal.ofReal (exp (-b/H+t/H^2)):=by
  let μ:=rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) b
  letI:IsProbabilityMeasure μ:=⟨actual_ray_hit_mass_one (wienerLaw_actual 1) (0:Fin 1) hb⟩
  let f(r:ℝ):ℝ:=exp (-r/H^2)
  let E:=Iic t
  have hf:Measurable f:=by unfold f;fun_prop
  have hNon:∀ᵐ r∂μ,0≤r:=by
    unfold μ rayHitTimeLaw
    have hT:Measurable (fun p:SpatialPath 1=>(exitTime .forward (rayDomain (0:Fin 1) b) (rayPole 1) p).toReal):=
      ENNReal.measurable_toReal.comp (exitTime_measurable (rayDomain_open _ _) _)
    exact (ae_map_iff hT.aemeasurable measurableSet_Ici).2 (ae_of_all _ fun p=>ENNReal.toReal_nonneg)
  have hInt:Integrable f μ:=Integrable.of_bound hf.aestronglyMeasurable 1 (hNon.mono fun r hr=>by
    rw [show ‖f r‖=f r from Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (sq_nonneg _)))
  have hLap:(∫r,f r∂μ)=exp (-b/H):=actual_ray_Laplace (wienerLaw_actual 1) (0:Fin 1) hb hH
  have hM:MeasurableSet E:=measurableSet_Iic
  have hIntLow:IntegrableOn (fun _:ℝ=>exp (-t/H^2)) E μ:=integrable_const _
  have hLower:(∫r in E,exp (-t/H^2) ∂μ)≤(∫r in E,f r∂μ):=by
    apply setIntegral_mono_on hIntLow hInt.integrableOn hM
    intro r hr
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg hr) (sq_nonneg H)
  have hUpper:=setIntegral_le_integral (s:=E) hInt (ae_of_all _ fun r=>(exp_pos _).le)
  rw [hLap] at hUpper
  have hProd:(μ E).toReal*exp (-t/H^2)≤exp (-b/H):=by
    have h:=hLower.trans hUpper
    rwa [setIntegral_const,smul_eq_mul,measureReal_def] at h
  have hReal:(μ E).toReal≤exp (-b/H+t/H^2):=by
    rw [exp_add,show t/H^2= -(-t/H^2) by ring,exp_neg,←div_eq_mul_inv]
    apply (le_div_iff₀ (exp_pos _)).2
    exact hProd
  change μ E≤_
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hReal

theorem actualRayEarly_sharp_exponent {b t:ℝ}(hb:0<b)(ht:0<t):
    rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) b (Iic t)≤ENNReal.ofReal (exp (-(b^2)/(4*t))):=by
  let H:=2*t/b
  have hH:0<H:=by unfold H;positivity
  have he:-b/H+t/H^2=-(b^2)/(4*t):=by
    unfold H
    field_simp [hb.ne',ht.ne'] <;> ring
  simpa only [he] using actualRayEarly_laplace_bound hb ht hH

theorem actualPointEarly_distance {a:Spatial 1}{z:SpaceTime 1}{t:ℝ≥0}
    (ht:0<t)(hb:0 < |z.1 0-a 0|):
    wienerMeasure 1 {p|pointReturnTime a z p≤(t:ℝ≥0∞)}≤
      ENNReal.ofReal (exp (-(|z.1 0-a 0|^2)/(4*(t:ℝ)))):=by
  rw [actualPointTimeLaw_Iic]
  rcases lt_trichotomy (z.1 0) (a 0) with h|h|h
  · rw [pointTimeLaw_left h,abs_of_neg (sub_neg.2 h)]
    have hB:-(z.1 0-a 0)=a 0-z.1 0:=by ring
    rw [hB]
    exact actualRayEarly_sharp_exponent (sub_pos.2 h) ht
  · exfalso
    rw [h,sub_self,abs_zero] at hb
    exact (lt_irrefl _ hb)
  · rw [pointTimeLaw_right h,abs_of_pos (sub_pos.2 h)]
    exact actualRayEarly_sharp_exponent (sub_pos.2 h) ht

end Caloric.Actual
