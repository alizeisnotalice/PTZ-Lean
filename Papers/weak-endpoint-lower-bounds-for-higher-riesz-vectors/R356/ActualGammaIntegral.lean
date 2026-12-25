import R356.ActualHarmonicGaussianFourier
namespace R356.Actual
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1800000

lemma gamma_kernel_integral {a q:ℝ} (ha:0<a) (hq:0<q):
    (∫ t in Ioi (0:ℝ),t^(a-1)*Real.exp (-q*t))=q^(-a)*Real.Gamma a:=by
  have h:=Real.integral_rpow_mul_exp_neg_mul_Ioi ha hq
  simp only [neg_mul,one_div,Real.inv_rpow hq.le,Real.rpow_neg hq.le] at h ⊢
  exact h

lemma gamma_kernel_integrable {a q:ℝ} (ha:0<a) (hq:0<q):
    IntegrableOn (fun t:ℝ=>t^(a-1)*Real.exp (-q*t)) (Ioi 0):=by
  by_contra h
  have H:=gamma_kernel_integral ha hq
  rw [integral_undef h] at H
  exact (mul_pos (Real.rpow_pos_of_pos hq _) (Real.Gamma_pos_of_pos ha)).ne' H.symm

lemma reciprocal_gamma_integral {a q:ℝ} (ha:0<a) (hq:0<q):
    (∫ t in Ioi (0:ℝ),t^(-a-1)*Real.exp (-q/t))=q^(-a)*Real.Gamma a:=by
  have H:=integral_comp_rpow_Ioi (fun s:ℝ=>s^(a-1)*Real.exp (-q*s)) (p:=-1) (by norm_num)
  calc
    _=(∫ t in Ioi (0:ℝ), (|(-1:ℝ)| * t^((-1:ℝ)-1)) •
        ((t^(-1:ℝ))^(a-1)*Real.exp (-q*t^(-1:ℝ)))):=by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change t^(-a-1)*Real.exp (-q/t)=(|(-1:ℝ)| * t^((-1:ℝ)-1)) • ((t^(-1:ℝ))^(a-1)*Real.exp (-q*t^(-1:ℝ)))
      have ht':0<t:=ht
      rw [smul_eq_mul,abs_neg,abs_one,one_mul,←Real.rpow_mul ht'.le,←mul_assoc,←Real.rpow_add ht']
      rw [show (-1:ℝ)-1+(-1)*(a-1)= -a-1 by ring,Real.rpow_neg_one,div_eq_mul_inv]
    _=_:=H.trans (gamma_kernel_integral ha hq)

lemma reciprocal_gamma_integrable {a q:ℝ} (ha:0<a) (hq:0<q):
    IntegrableOn (fun t:ℝ=>t^(-a-1)*Real.exp (-q/t)) (Ioi 0):=by
  by_contra h
  have H:=reciprocal_gamma_integral ha hq
  rw [integral_undef h] at H
  exact (mul_pos (Real.rpow_pos_of_pos hq _) (Real.Gamma_pos_of_pos ha)).ne' H.symm

def timeCut (n:ℕ):Set ℝ:=Icc (1/((n:ℝ)+1)) ((n:ℝ)+1)
lemma timeCut_measurable (n:ℕ):MeasurableSet (timeCut n):=measurableSet_Icc
lemma timeCut_subset (n:ℕ):timeCut n⊆Ioi (0:ℝ):=fun _ ht=>lt_of_lt_of_le (by positivity) ht.1

/-- Monotone exhaustion of all positive times, genuinely both ends. -/
theorem timeCut_tendsto_integral {g:ℝ→ℝ} (hg:IntegrableOn g (Ioi 0)):
    Tendsto (fun n=>∫ t in timeCut n,g t) atTop (𝓝 (∫ t in Ioi (0:ℝ),g t)):=by
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  have hG:Integrable g μ:=hg
  have hInt (n:ℕ): (∫ t,(timeCut n).indicator g t ∂μ)=∫ t in timeCut n,g t:=by
    rw [integral_indicator (timeCut_measurable n),Measure.restrict_restrict (timeCut_measurable n)]
    rw [inter_eq_left.mpr (timeCut_subset n)]
  simp_rw [←hInt]
  apply tendsto_integral_of_dominated_convergence (fun t=>|g t|)
  · intro n
    exact hG.aestronglyMeasurable.indicator (timeCut_measurable n)
  · exact hG.norm
  · intro n
    exact Eventually.of_forall (fun t=>by by_cases ht:t∈timeCut n <;> simp [ht,Real.norm_eq_abs])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht':0<t:=ht
    have hA:∀ᶠ n:ℕ in atTop,t∈timeCut n:=by
      have hL:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=R248.Actual.fluxEps_tendsto
      have hR:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      filter_upwards [hL.eventually_lt_const ht',hR.eventually_ge_atTop t] with n h1 h2
      exact ⟨h1.le,h2⟩
    exact tendsto_const_nhds.congr' (hA.mono fun n hn=>(indicator_of_mem hn _).symm)

end
end R356.Actual
