import AcuteSets.GaussianTailMoments
import AcuteSets.InteriorMinorant

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped ENNReal BigOperators

theorem exp_remainder_series (s : ℝ) : Real.exp s-1-s=∑' n : ℕ,s^(n+2)/((n+2).factorial:ℝ) := by
  have h := (Real.summable_pow_div_factorial s).sum_add_tsum_nat_add 2
  rw [←show Real.exp s=∑' n : ℕ,s^n/(n.factorial:ℝ) by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

def remainderTailE (t : ℝ) := ∫⁻ s in Ioi (0:ℝ),Qe t s*ENNReal.ofReal (Real.exp s-1-s)

/-- Exact positive exponential-series sum and uniform moment recurrence
bound on the original higher-order density penalty. -/
theorem remainderTailE_bound {t : ℝ} (ht : 0<t) (ht1 : t<1) :
    remainderTailE t≤ENNReal.ofReal ((134/1000:ℝ)*t^3/(1-t)) := by
  let F := fun (n : ℕ) (s : ℝ)=>Qe t s*ENNReal.ofReal (s^(n+2)/((n+2).factorial:ℝ))
  have hm (n : ℕ) : Measurable (F n) := by unfold F;exact (Qe_measurable t).mul ((show Continuous (fun s : ℝ=>s^(n+2)/((n+2).factorial:ℝ)) from by fun_prop).measurable.ennreal_ofReal)
  have hpoint : ∀ᵐ s ∂(volume:Measure ℝ).restrict (Ioi 0),Qe t s*ENNReal.ofReal (Real.exp s-1-s)=∑' n,F n s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hsumm := (Real.summable_pow_div_factorial s).comp_injective (show Function.Injective (fun n : ℕ=>n+2) from by intro a b h;change a+2=b+2 at h;omega)
    rw [exp_remainder_series,ENNReal.ofReal_tsum_of_nonneg (fun n=>div_nonneg (pow_nonneg hs.le _) (by positivity)) hsumm,ENNReal.tsum_mul_left]
  unfold remainderTailE
  rw [lintegral_congr_ae hpoint,lintegral_tsum (fun n=>(hm n).aemeasurable)]
  have he (n : ℕ) : ∫⁻ s in Ioi (0:ℝ),F n s=ENNReal.ofReal (t^(n+3)*tailCoefficient (n+2)) := by
    exact tail_power_E ht (n+2)
  simp_rw [he]
  have hle (n : ℕ) : ENNReal.ofReal (t^(n+3)*tailCoefficient (n+2))≤ENNReal.ofReal ((134/1000:ℝ)*t^3*t^n) := by
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left (tailCoefficient_upper (k:=n+2) (by omega)) (pow_nonneg ht.le (n+3))
    calc
      _ ≤ t^(n+3)*(134/1000:ℝ) := h
      _ = _ := by rw [pow_add];ring
  refine (ENNReal.tsum_le_tsum hle).trans_eq ?_
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) ((summable_geometric_of_lt_one ht.le ht1).mul_left ((134/1000:ℝ)*t^3)),tsum_mul_left,tsum_geometric_of_lt_one ht.le ht1]
  rfl

theorem linearTail_integrable {t : ℝ} (ht : 0<t) : IntegrableOn (fun s=>2*s*normalQ (s/t)) (Ioi 0) := by
  have h := (normalQ_scaled_s_integrable ht le_rfl).const_mul 2
  have he : (fun s : ℝ=>2*s*normalQ (s/t))=(fun s=>2*(normalQ (s/t)*s)) := by funext s;ring
  rw [he]
  exact h

theorem linearTail_total {t : ℝ} (ht : 0<t) : (∫ s in Ioi (0:ℝ),2*s*normalQ (s/t))=t^2/2 := by
  have he := tail_power_E ht 1
  norm_num [tailCoefficient_one] at he
  have h0 := normalQ_scaled_s_integrable ht le_rfl
  have hnon : 0≤ᵐ[(volume:Measure ℝ).restrict (Ioi 0)] (fun s=>normalQ (s/t)*s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (normalQ_nonneg _) hs.le
  have hpos : 0≤∫ s in Ioi (0:ℝ),normalQ (s/t)*s := integral_nonneg_of_ae hnon
  have hE : (∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal (normalQ (s/t)*s))=ENNReal.ofReal (t^2/4) := by
    rw [show t^2/4=t^2*(1/4) by ring,←he]
    apply lintegral_congr
    intro s
    rw [Qe,←ENNReal.ofReal_mul (normalQ_nonneg _)]
  rw [←ofReal_integral_eq_lintegral_ofReal h0 hnon] at hE
  have hreal := congrArg ENNReal.toReal hE
  rw [ENNReal.toReal_ofReal hpos,ENNReal.toReal_ofReal (by positivity)] at hreal
  have hh : (fun s : ℝ=>2*s*normalQ (s/t))=(fun s=>2*(normalQ (s/t)*s)) := by funext s;ring
  rw [hh,integral_const_mul,hreal]
  ring

theorem remainderTail_integrable {t h : ℝ} (ht : 0<t) (hh : 0≤h) :
    IntegrableOn (fun s=>normalQ (s/t)*(Real.exp s-1-s)) (Ioi h) := by
  have hi := ((normalQ_scaled_exp_integrable ht hh).sub (normalQ_scaled_integrable ht hh)).sub (normalQ_scaled_s_integrable ht hh)
  have he : (fun s : ℝ=>normalQ (s/t)*(Real.exp s-1-s))=((fun s : ℝ=>normalQ (s/t)*Real.exp s)-(fun s : ℝ=>normalQ (s/t)))-(fun s : ℝ=>normalQ (s/t)*s) := by funext s;change normalQ (s/t)*(Real.exp s-1-s)=normalQ (s/t)*Real.exp s-normalQ (s/t)-normalQ (s/t)*s;ring
  rw [he]
  exact hi

theorem remainderTail_real_bound {t : ℝ} (ht : 0<t) (ht1 : t<1) :
    (∫ s in Ioi (0:ℝ),normalQ (s/t)*(Real.exp s-1-s))≤(134/1000:ℝ)*t^3/(1-t) := by
  have hn : 0≤ᵐ[(volume:Measure ℝ).restrict (Ioi 0)] (fun s=>normalQ (s/t)*(Real.exp s-1-s)) :=
    ae_of_all _ (fun s=>mul_nonneg (normalQ_nonneg _) (by linarith [Real.add_one_le_exp s]))
  have h := remainderTailE_bound ht ht1
  unfold remainderTailE at h
  simp_rw [Qe,←ENNReal.ofReal_mul (normalQ_nonneg _)] at h
  rw [←ofReal_integral_eq_lintegral_ofReal (remainderTail_integrable ht le_rfl) hn] at h
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.le _)) (sub_nonneg.mpr ht1.le))).mp h

/-- The exact finite subtraction from the linear tail term using the
original Q(z) ≥ 1/2 − 2z/5. -/
theorem linearTail_prefix {t h : ℝ} (ht : 0<t) (hh : 0≤h) :
    h^2/2-4*h^3/(15*t)≤∫ s in (0:ℝ)..h,2*s*normalQ (s/t) := by
  let F := fun s : ℝ=>2*s*(1/2-2*(s/t)/5)
  have hc : Continuous F := by unfold F;fun_prop
  have hqi : IntervalIntegrable (fun s=>2*s*normalQ (s/t)) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
    exact (linearTail_integrable ht).mono_set Ioc_subset_Ioi_self
  have hm := intervalIntegral.integral_mono_on hh (hc.intervalIntegrable 0 h) hqi (fun s hs=>mul_le_mul_of_nonneg_left (normalQ_affine (div_nonneg hs.1 ht.le)) (mul_nonneg (by norm_num : (0:ℝ)≤2) hs.1))
  let G := fun s : ℝ=>s^2/2-4*s^3/(15*t)
  have hd (s : ℝ) : HasDerivAt G (F s) s := by
    convert ((hasDerivAt_pow 2 s).div_const 2).sub (((hasDerivAt_pow 3 s).const_mul 4).div_const (15*t)) using 1 <;> simp [G,F] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>hd s) (hc.intervalIntegrable 0 h)] at hm
  simpa [G] using hm

/-- Exact original rational bound for the true distance-density penalty
at t=1/40, h=3/400. -/
theorem densityPenalty_paper_bound : densityPenalty paperT paperH≤90799/312000000 := by
  have ht : 0<paperT := by norm_num [paperT]
  have ht1 : paperT<1 := by norm_num [paperT]
  have hh : 0≤paperH := by norm_num [paperH]
  have hI := linearTail_integrable ht
  have hJ := remainderTail_integrable ht hh
  have hf := integral_diff (μ:=(volume:Measure ℝ)) (f:=fun s=>2*s*normalQ (s/paperT)) measurableSet_Ioi hI (Ioi_subset_Ioi hh)
  rw [show Ioi (0:ℝ)\Ioi paperH=Ioc 0 paperH by ext x;simp only [mem_diff,mem_Ioi,mem_Ioc,not_lt],←intervalIntegral.integral_of_le hh,linearTail_total ht] at hf
  have hpre := linearTail_prefix ht hh
  have hr := setIntegral_mono_set (remainderTail_integrable ht le_rfl) (ae_of_all _ (fun s=>mul_nonneg (normalQ_nonneg _) (by linarith [Real.add_one_le_exp s]))) (Ioi_subset_Ioi hh).eventuallyLE
  have hr' := remainderTail_real_bound ht ht1
  unfold densityPenalty
  have he : (fun s : ℝ=>normalQ (s/paperT)*(Real.exp s-1+s))=(fun s=>2*s*normalQ (s/paperT)+normalQ (s/paperT)*(Real.exp s-1-s)) := by funext s;ring
  rw [he,integral_add (hI.mono_set (Ioi_subset_Ioi hh)) hJ]
  norm_num [paperT,paperH] at *
  linarith

end AcuteSets
