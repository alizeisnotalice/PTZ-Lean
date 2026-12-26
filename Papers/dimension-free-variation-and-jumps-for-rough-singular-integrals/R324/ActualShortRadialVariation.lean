import R324.ActualCircularEnergyDef
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def weightedRadialIntegral (a:ℝ→ℂ)(u v:ℝ):ℂ:=
  ∫t in Ioc u v,(t:ℂ)⁻¹*a t

theorem actual_short_radial_interval_bound {a:ℝ→ℂ}(ha:Measurable a){u v:ℝ}
    (hu:1≤u)(hv:v≤2)(huv:u≤v):
    ENNReal.ofReal (‖weightedRadialIntegral a u v‖^2)≤
      ∫⁻t in Ioc u v,radialEnergyWeight t*ENNReal.ofReal (‖a t‖^2):=by
  let η:Measure ℝ:=volume.restrict (Ioc u v)
  let f:ℝ→ℂ:=fun t=>(t:ℂ)⁻¹*a t
  let F:ℝ→ℝ≥0∞:=fun t=>ENNReal.ofReal ‖f t‖
  let G:ℝ→ℝ≥0∞:=fun _=>1
  have hF:Measurable F:=((Complex.continuous_ofReal.measurable.inv.mul ha).norm.ennreal_ofReal)
  have hG:Measurable G:=measurable_const
  have hH:=ENNReal.lintegral_mul_le_Lp_mul_Lq η Real.HolderConjugate.two_two hF.aemeasurable hG.aemeasurable
  have h1:η univ≤1:=by
    change volume.restrict (Ioc u v) univ≤1
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hG2:(∫⁻t,G t^(2:ℝ) ∂η)^(1/2:ℝ)≤1:=by
    have he:(∫⁻t,G t^(2:ℝ) ∂η)=η univ:=by simp [G]
    rw [he]
    simpa using ENNReal.rpow_le_rpow h1 (by norm_num:0≤(1/2:ℝ))
  have hLeft:(∫⁻t,(F*G) t ∂η)=∫⁻t,F t ∂η:=by simp [G]
  rw [hLeft] at hH
  have hStep:(∫⁻t,F t ∂η)≤(∫⁻t,F t^(2:ℝ) ∂η)^(1/2:ℝ):=
    hH.trans (mul_le_of_le_one_right' hG2)
  have hSquare:=ENNReal.rpow_le_rpow hStep (by norm_num:0≤(2:ℝ))
  rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at hSquare
  have hN:ENNReal.ofReal ‖weightedRadialIntegral a u v‖≤∫⁻t,F t ∂η:=by
    rw [ofReal_norm_eq_enorm]
    exact (enorm_integral_le_lintegral_enorm f).trans_eq (lintegral_congr fun t=>(ofReal_norm_eq_enorm _).symm)
  have hSq:=ENNReal.rpow_le_rpow hN (by norm_num:0≤(2:ℝ))
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)] at hSq
  -- ENNReal powers of genuine norms; convert all exponent 2 back to nat.
  have hP:∀ᵐt∂η,F t^(2:ℝ)≤radialEnergyWeight t*ENNReal.ofReal (‖a t‖^2):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1:1<t:=hu.trans_lt ht.1
    unfold F f radialEnergyWeight
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),Real.rpow_two,
      norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans ht1),
      ←ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans ht1).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      have hh:=inv_le_one_of_one_le₀ ht1.le
      nlinarith only [mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (zero_lt_one.trans ht1).le)]) (sq_nonneg _)
  have hEnergy:=lintegral_mono_ae hP
  have hFinal:=hSq.trans (hSquare.trans hEnergy)
  simpa only [Real.rpow_two] using hFinal

/-- Any finite genuinely disjoint family of short intervals charges one
and only one radial square energy. All endpoints are real and arbitrary. -/
theorem actual_short_radial_disjoint_sum {a:ℝ→ℂ}(ha:Measurable a){I:Type*}(S:Finset I)(u v:I→ℝ)
    (hU:∀i∈S,1≤u i)(hV:∀i∈S,v i≤2)(hUV:∀i∈S,u i≤v i)
    (hDis:Set.PairwiseDisjoint (↑S:Set I) (fun i=>Ioc (u i) (v i))):
    ∑i∈S,ENNReal.ofReal (‖weightedRadialIntegral a (u i) (v i)‖^2)≤radialSquare a:=by
  refine (Finset.sum_le_sum (fun i hi=>actual_short_radial_interval_bound ha (hU i hi) (hV i hi) (hUV i hi))).trans ?_
  rw [←lintegral_biUnion_finset hDis (fun _ _=>measurableSet_Ioc)]
  unfold radialSquare
  refine lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
  intro t ht
  rcases Set.mem_iUnion₂.mp ht with ⟨i,hi,hit⟩
  exact ⟨(hU i hi).trans_lt hit.1,hit.2.trans (hV i hi)⟩
end
end R324
