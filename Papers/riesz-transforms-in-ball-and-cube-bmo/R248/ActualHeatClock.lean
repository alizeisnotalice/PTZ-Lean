import R248.ActualEuclideanHeat
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Actual positive Gaussian heat clock, its normalized Gamma integral,
and the strong L² convergence of truncated Riesz multipliers. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

theorem gamma_scaled_integrable {a r:ℝ} (ha:0<a) (hr:0<r):
    IntegrableOn (fun t:ℝ=>t^(a-1)*Real.exp (-(r*t))) (Ioi 0):=by
  have H:= (integrableOn_Ioi_comp_mul_left_iff (fun t:ℝ=>Real.exp (-t)*t^(a-1)) 0 hr).mpr (by
    simpa using Real.GammaIntegral_convergent ha)
  apply (H.const_mul (r^(-(a-1)))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0<t:=ht
  rw [Real.mul_rpow hr.le hp.le,Real.rpow_neg hr.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hr (a-1))]
  ring

def heatClock (r t:ℝ):ℝ:=t^(-(1:ℝ)/2)*Real.exp (-(r*t))

theorem heatClock_integrable {r:ℝ} (hr:0<r):IntegrableOn (heatClock r) (Ioi 0):=by
  unfold heatClock
  rw [show (-(1:ℝ)/2)=(1/2:ℝ)-1 by ring]
  exact gamma_scaled_integrable (a:=1/2) (by norm_num) hr

theorem heatClock_total {r:ℝ} (hr:0<r):∫ t in Ioi 0,heatClock r t=Real.sqrt Real.pi / Real.sqrt r:=by
  unfold heatClock
  rw [show (-(1:ℝ)/2)=(1/2:ℝ)-1 by ring,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr,
    Real.Gamma_one_half_eq,←Real.sqrt_eq_rpow,Real.sqrt_div (by norm_num),Real.sqrt_one]
  ring

def clockWindow (n:ℕ):Set ℝ:=Icc (1/((n:ℝ)+1)) ((n:ℝ)+1)

theorem clockWindow_mono:Monotone clockWindow:=by
  intro n m h t ht
  have hnm : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
  change 1/((m:ℝ)+1) ≤ t ∧ t ≤ (m:ℝ)+1
  change 1/((n:ℝ)+1) ≤ t ∧ t ≤ (n:ℝ)+1 at ht
  exact ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) ht.1,by linarith [ht.2]⟩

theorem clockWindow_iUnion:⋃ n,clockWindow n=Ioi 0:=by
  ext t;constructor
  · intro ht
    obtain ⟨n,hn⟩:=mem_iUnion.mp ht
    exact lt_of_lt_of_le (by positivity : 0<1/((n:ℝ)+1)) hn.1
  · intro ht
    have htpos:0<t:=ht
    obtain ⟨n,hn⟩:=exists_nat_gt (max t (1/t))
    have h1:t<(n:ℝ):=lt_of_le_of_lt (le_max_left _ _) hn
    have h2:1/t<(n:ℝ):=lt_of_le_of_lt (le_max_right _ _) hn
    apply mem_iUnion.mpr
    refine ⟨n,?_,by linarith⟩
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).2
    have :1<t*(n:ℝ) := by simpa [mul_comm] using (div_lt_iff₀ htpos).mp h2
    nlinarith

def clockFactor {d:ℕ} (ξ:Space d):ℝ:=2*Real.pi*‖ξ‖/Real.sqrt Real.pi

def clockRate {d:ℕ} (ξ:Space d):ℝ:=4*Real.pi^2*‖ξ‖^2

def clockTheta {d:ℕ} (S:Set ℝ) (ξ:Space d):ℝ:=
  clockFactor ξ * ∫ t in S,heatClock (clockRate ξ) t

theorem clockRate_pos {d:ℕ} {ξ:Space d} (hξ:ξ ≠ 0):0<clockRate ξ:=by
  unfold clockRate;positivity

theorem clockFactor_nonneg {d:ℕ} (ξ:Space d):0≤clockFactor ξ:=by unfold clockFactor;positivity

theorem clockTheta_total {d:ℕ} {ξ:Space d} (hξ:ξ ≠ 0):clockTheta (Ioi 0) ξ=1:=by
  unfold clockTheta
  rw [heatClock_total (clockRate_pos hξ)]
  have hp:0<Real.pi:=Real.pi_pos
  have hnorm:0<‖ξ‖:=norm_pos_iff.mpr hξ
  have hs:Real.sqrt (clockRate ξ)=2*Real.pi*‖ξ‖:=by
    unfold clockRate
    rw [show 4*Real.pi^2*‖ξ‖^2=(2*Real.pi*‖ξ‖)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [hs]
  unfold clockFactor
  field_simp [ne_of_gt (Real.sqrt_pos.2 hp),hp.ne',hnorm.ne']

theorem heatClock_nonneg {r t:ℝ} (ht:0≤t):0≤heatClock r t:=by unfold heatClock;positivity

theorem clockTheta_nonneg {d:ℕ} {S:Set ℝ} (hS:MeasurableSet S) (hS0:S⊆Ioi 0) (ξ:Space d):0≤clockTheta S ξ:=by
  apply mul_nonneg (clockFactor_nonneg ξ)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hS] with t ht
  exact heatClock_nonneg (le_of_lt (hS0 ht))

theorem clockTheta_le_one {d:ℕ} {S:Set ℝ} (hS:MeasurableSet S) (hS0:S⊆Ioi 0)
    (ξ:Space d):clockTheta S ξ≤1:=by
  by_cases hξ:ξ=0
  · simp [hξ,clockTheta,clockFactor]
  · rw [←clockTheta_total hξ]
    unfold clockTheta
    apply mul_le_mul_of_nonneg_left _ (clockFactor_nonneg ξ)
    exact setIntegral_mono_set (heatClock_integrable (clockRate_pos hξ))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact heatClock_nonneg (le_of_lt ht))
      (Eventually.of_forall hS0)

theorem clockTheta_measurable {d:ℕ} (S:Set ℝ):Measurable (clockTheta (d:=d) S):=by
  unfold clockTheta
  have hM:Measurable (fun z:Space d×ℝ=>heatClock (clockRate z.1) z.2):=by
    unfold heatClock clockRate
    fun_prop
  exact (by unfold clockFactor;fun_prop : Measurable (clockFactor (d:=d))).mul (hM.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict S)).measurable

theorem clockTheta_tendsto {d:ℕ} {ξ:Space d} (hξ:ξ≠0):
    Tendsto (fun n=>clockTheta (clockWindow n) ξ) atTop (𝓝 1):=by
  rw [←clockTheta_total hξ]
  apply tendsto_const_nhds.mul
  have H:=tendsto_setIntegral_of_monotone (s:=clockWindow) (μ:=volume) (f:=heatClock (clockRate ξ))
    (fun _=>measurableSet_Icc) clockWindow_mono (by
      rw [clockWindow_iUnion];exact heatClock_integrable (clockRate_pos hξ))
  rwa [clockWindow_iUnion] at H

def truncatedMultiplier {d:ℕ} (j:Fin d) (S:Set ℝ) (ξ:Space d):ℂ:=
  multiplier j ξ * (clockTheta S ξ:ℂ)

theorem truncatedMultiplier_measurable {d:ℕ} (j:Fin d) (S:Set ℝ):
    Measurable (truncatedMultiplier j S):=
  (multiplier_measurable j).mul (Complex.measurable_ofReal.comp (clockTheta_measurable S))

theorem truncatedMultiplier_norm_le {d:ℕ} (j:Fin d) {S:Set ℝ} (hS:MeasurableSet S)
    (hS0:S⊆Ioi 0) (ξ:Space d):‖truncatedMultiplier j S ξ‖≤1:=by
  rw [truncatedMultiplier,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (clockTheta_nonneg hS hS0 ξ)]
  exact mul_le_one₀ (multiplier_norm_le_one j ξ) (clockTheta_nonneg hS hS0 ξ) (clockTheta_le_one hS hS0 ξ)

theorem clockWindow_pos (n:ℕ):clockWindow n⊆Ioi 0:=by
  intro t ht
  exact lt_of_lt_of_le (by positivity : 0<1/((n:ℝ)+1)) ht.1

theorem truncatedMultiplier_tendsto {d:ℕ} (j:Fin d) (ξ:Space d):
    Tendsto (fun n=>truncatedMultiplier j (clockWindow n) ξ) atTop (𝓝 (multiplier j ξ)):=by
  by_cases hξ:ξ=0
  · subst ξ;simp [truncatedMultiplier,multiplier]
  · have h:=(tendsto_const_nhds (x:=multiplier j ξ)).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (clockTheta_tendsto hξ))
    simpa [truncatedMultiplier] using h

def clockTruncatedRiesz {d:ℕ} (j:Fin d) (n:ℕ) (f:L2Space d):L2Space d:=
  (R493.actualFourierL2 d).symm (frequencyMultiply (truncatedMultiplier j (clockWindow n))
    (truncatedMultiplier_measurable j _) (truncatedMultiplier_norm_le j measurableSet_Icc (clockWindow_pos n))
    (R493.actualFourierL2 d f))

theorem clockTruncatedRiesz_tendsto {d:ℕ} (j:Fin d) (f:L2Space d):
    Tendsto (fun n=>clockTruncatedRiesz j n f) atTop (𝓝 (riesz j f)):=by
  let F:=R493.actualFourierL2 d f
  let G:L2Space d:=frequencyMultiply (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j) F
  let G_n:ℕ→L2Space d:=fun n=>frequencyMultiply (truncatedMultiplier j (clockWindow n))
    (truncatedMultiplier_measurable j _) (truncatedMultiplier_norm_le j measurableSet_Icc (clockWindow_pos n)) F
  have hsq:∀ n,‖G_n n-G‖^2=∫ ξ,‖(truncatedMultiplier j (clockWindow n) ξ-multiplier j ξ)*F ξ‖^2:=by
    intro n
    rw [l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (G_n n) G,frequencyMultiply_ae (multiplier j) _ _ F,
      frequencyMultiply_ae (truncatedMultiplier j (clockWindow n)) _ _ F] with ξ h₁ h₂ h₃
    rw [h₁,Pi.sub_apply]
    change ‖(G_n n) ξ-G ξ‖^2=_
    rw [show G ξ=multiplier j ξ*F ξ from h₂,show G_n n ξ=truncatedMultiplier j (clockWindow n) ξ*F ξ from h₃,sub_mul]
  have hD:Tendsto (fun n=>∫ ξ,‖(truncatedMultiplier j (clockWindow n) ξ-multiplier j ξ)*F ξ‖^2) atTop (𝓝 (0:ℝ)):=by
    suffices HD:Tendsto (fun n=>∫ ξ,‖(truncatedMultiplier j (clockWindow n) ξ-multiplier j ξ)*F ξ‖^2) atTop (𝓝 (∫ _ : Space d, (0:ℝ))) by simpa using HD
    refine tendsto_integral_of_dominated_convergence (f:=fun _=> (0:ℝ)) (fun ξ=>4*‖F ξ‖^2)
      (fun n=>(((truncatedMultiplier_measurable j (clockWindow n)).sub (multiplier_measurable j)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable F)).norm.pow 2)
      ((l2_norm_sq_integrable F).const_mul 4) ?_ ?_
    · intro n
      filter_upwards with ξ
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h:=norm_sub_le (truncatedMultiplier j (clockWindow n) ξ) (multiplier j ξ)
      have h1 : ‖truncatedMultiplier j (clockWindow n) ξ‖≤1 := truncatedMultiplier_norm_le j measurableSet_Icc (clockWindow_pos n) ξ
      have h2:=multiplier_norm_le_one j ξ
      exact (show ‖truncatedMultiplier j (clockWindow n) ξ-multiplier j ξ‖^2≤(2:ℝ)^2 from pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2).trans (by norm_num)
    · filter_upwards with ξ
      have h:=((truncatedMultiplier_tendsto j ξ).sub (tendsto_const_nhds (x:=multiplier j ξ))).mul (tendsto_const_nhds (x:=F ξ))
      simpa using h.norm.pow 2
  have ht:Tendsto (fun n=>‖G_n n-G‖^2) atTop (𝓝 0):=by simpa only [hsq] using hD
  have ht':Tendsto (fun n=>‖G_n n-G‖) atTop (𝓝 0):=by
    have H:=Real.continuous_sqrt.continuousAt.tendsto.comp ht
    change Tendsto (fun n=>Real.sqrt (‖G_n n-G‖^2)) atTop (𝓝 (Real.sqrt 0)) at H
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_zero] using H
  have hG:Tendsto G_n atTop (𝓝 G):=tendsto_iff_norm_sub_tendsto_zero.mpr ht'
  have H:Continuous (R493.actualFourierL2 d).symm:=(R493.actualFourierL2 d).symm.continuous
  change Tendsto (fun n=>(R493.actualFourierL2 d).symm (G_n n)) atTop
    (𝓝 ((R493.actualFourierL2 d).symm G))
  exact H.continuousAt.tendsto.comp hG

end
end R248.Actual
