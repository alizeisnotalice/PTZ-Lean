import AcuteSets.HeatLowerLiteral

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem normalPhi_formula (x : ℝ) : normalPhi x=(Real.sqrt (2*Real.pi))⁻¹*Real.exp (-x^2/2) := by
  rw [normalPhi,gaussianPDFReal_def]
  simp only [NNReal.coe_one,mul_one,sub_zero,div_one]

theorem normalPhi_zero_lt : normalPhi 0 < 399/1000 := by
  rw [normalPhi_formula];simp only [zero_pow (by decide : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,mul_one]
  have hs := Real.sqrt_pos.2 (show 0<2*Real.pi by positivity)
  have hs2 := Real.sq_sqrt (show 0≤2*Real.pi by positivity)
  have h : (1000/399:ℝ)<Real.sqrt (2*Real.pi) := by
    by_contra! hb
    have hbad := mul_le_mul hb hb hs.le (by norm_num : (0:ℝ)≤1000/399)
    nlinarith [Real.pi_gt_d4]
  rw [inv_eq_one_div,div_lt_iff₀ hs]
  linarith

theorem normalPhi_le_zero (x : ℝ) : normalPhi x≤normalPhi 0 := by
  rw [normalPhi_formula,normalPhi_formula]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg x]

theorem exp_neg_quadratic_upper {x : ℝ} (hx : 0≤x) : Real.exp (-x)≤1-x+x^2/2 := by
  let f := fun x : ℝ=>1-x+x^2/2-Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt f (-1+x+Real.exp (-x)) x := by
    have h := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_id x).neg.exp)
    convert h using 1 <;> simp <;> ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun x=>(hd x).differentiableAt) (fun z=>by rw [(hd z).deriv];linarith [Real.add_one_le_exp (-z)])
  have h := hm hx
  norm_num [f] at h
  linarith

theorem normalPhi_at_q_lt : normalPhi (3/10)<3815/10000 := by
  have he := exp_neg_quadratic_upper (x:=(3/10:ℝ)^2/2) (by positivity)
  have h0 := normalPhi_zero_lt
  have h0n := (normalPhi_pos 0).le
  have hf (x : ℝ) : normalPhi x=normalPhi 0*Real.exp (-x^2/2) := by rw [normalPhi_formula,normalPhi_formula];norm_num
  rw [hf]
  have h := mul_le_mul_of_nonneg_left he h0n
  norm_num at h
  linarith

theorem normalPhi_integrable : Integrable normalPhi := integrable_gaussianPDFReal _ _

theorem normalQ_zero : normalQ 0=1/2 := by
  have he : (fun x : ℝ=>normalPhi |x|)=normalPhi := by funext x;rw [normalPhi_formula,normalPhi_formula,sq_abs]
  have hi := @integral_comp_abs normalPhi
  rw [he,show (∫ x : ℝ,normalPhi x)=1 from integral_gaussianPDFReal_eq_one 0 (v:=1) (by norm_num)] at hi
  rw [normalQ_integral,←Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ:=(volume:Measure ℝ)))]
  linarith

theorem normalQ_interval {z : ℝ} (hz : 0≤z) : normalQ z=1/2-∫ x in (0:ℝ)..z,normalPhi x := by
  have h := integral_diff (μ:=(volume:Measure ℝ)) (f:=normalPhi) measurableSet_Ici
    (normalPhi_integrable.integrableOn (s:=Ici 0)) (Ici_subset_Ici.mpr hz)
  rw [show Ici (0:ℝ)\Ici z=Ico 0 z by ext x;simp only [mem_diff,mem_Ici,mem_Ico,not_le],←normalQ_integral,←normalQ_integral,normalQ_zero,
    Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ:=(volume:Measure ℝ))),←intervalIntegral.integral_of_le hz] at h
  linarith

theorem normalQ_affine {z : ℝ} (hz : 0≤z) : 1/2-2*z/5≤normalQ z := by
  rw [normalQ_interval hz]
  have h := intervalIntegral.integral_mono_on hz (normalPhi_integrable.intervalIntegrable) (continuous_const.intervalIntegrable _ _)
    (fun x hx=>(normalPhi_le_zero x).trans (show normalPhi 0≤2/5 by linarith [normalPhi_zero_lt]))
  rw [intervalIntegral.integral_const] at h
  simp only [sub_zero,smul_eq_mul] at h
  linarith

theorem normalQ_at_q_gt : (3819/10000:ℝ)<normalQ (3/10) := by
  let q : ℝ := 3/10
  rw [normalQ_interval (show 0≤q by norm_num [q])]
  let p := fun z : ℝ=>(399/1000:ℝ)*(1-z^2/2+z^4/8)
  have hp (z : ℝ) : normalPhi z≤p z := by
    have he := exp_neg_quadratic_upper (x:=z^2/2) (by positivity)
    have h0 := normalPhi_zero_lt.le
    have hf : normalPhi z=normalPhi 0*Real.exp (-z^2/2) := by rw [normalPhi_formula,normalPhi_formula];norm_num
    rw [hf]
    have h := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-z^2/2)).le
    calc
      _ ≤ (399/1000:ℝ)*Real.exp (-z^2/2) := h
      _ ≤ p z := by dsimp only [p];convert mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤399/1000) using 1 <;> ring_nf
  have hpc : Continuous p := by unfold p;fun_prop
  have h := intervalIntegral.integral_mono_on (show 0≤q by norm_num [q]) (normalPhi_integrable.intervalIntegrable) (hpc.intervalIntegrable _ _) (fun z _=>hp z)
  let P := fun z : ℝ=>(399/1000:ℝ)*(z-z^3/6+z^5/40)
  have hd (z : ℝ) : HasDerivAt P (p z) z := by
    convert (((hasDerivAt_id z).sub ((hasDerivAt_pow 3 z).div_const 6)).add ((hasDerivAt_pow 5 z).div_const 40)).const_mul (399/1000:ℝ) using 1 <;> simp [P,p] <;> ring
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>hd z) (hpc.intervalIntegrable 0 q)
  rw [hv] at h
  norm_num [P,q] at h
  linarith

end AcuteSets
