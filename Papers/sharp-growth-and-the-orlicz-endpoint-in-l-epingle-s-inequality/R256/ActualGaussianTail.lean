import R256.ActualLowerMesh

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

theorem gaussian_tail_unit_interval {a : ℝ} (ha : 0 ≤ a) :
    (1/3 : ℝ)*Real.exp (-(a+1)^2/2) ≤
      (gaussianReal 0 1 (Ioc a (a+1))).toReal := by
  let C := (1/3:ℝ)*Real.exp (-(a+1)^2/2)
  have hC : 0 ≤ C := by positivity
  have hpoint (x : ℝ) (hx : x ∈ Ioc a (a+1)) : C ≤ gaussianPDFReal 0 1 x := by
    have hx0 : 0 ≤ x := ha.trans hx.1.le
    have hsq : x^2 ≤ (a+1)^2 := by nlinarith [hx.2]
    have h_exp := Real.exp_le_exp.mpr (show -(a+1)^2/2 ≤ -x^2/2 by linarith)
    have hc : (1/3:ℝ) ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
      have hs : Real.sqrt (2*Real.pi) ≤ 3 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
      linarith
    unfold C
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
    exact mul_le_mul hc h_exp (Real.exp_pos _).le (by positivity)
  have hconst : IntegrableOn (fun _ : ℝ => C) (Ioc a (a+1)) := by
    apply integrableOn_const
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    · exact enorm_ne_top
  have hI := setIntegral_mono_on hconst (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hpoint
  rw [setIntegral_const, smul_eq_mul,Measure.real_def,Real.volume_Ioc,
    show a+1-a=1 by ring,ENNReal.ofReal_one,ENNReal.toReal_one,one_mul] at hI
  rw [gaussianReal_apply_eq_integral _ (by norm_num : (1:ℝ≥0)≠0),ENNReal.toReal_ofReal (hC.trans hI)]
  exact hI

noncomputable def meshThreshold (J : ℕ) : ℝ :=
  (1/4:ℝ)*Real.sqrt (Real.log ((J:ℝ)+1))

theorem gaussian_mesh_allbad_small (J : ℕ) (hJ : 200 ≤ J)
    (hlog : 16 ≤ Real.log ((J:ℝ)+1)) :
    (gaussianReal 0 1
        (Icc (-((1+Real.sqrt 2)*meshThreshold J)) ((1+Real.sqrt 2)*meshThreshold J))) ^ J ≤
       (1/4 : ℝ≥0∞) := by
  let L := Real.log ((J:ℝ)+1)
  let a := (1+Real.sqrt 2)*meshThreshold J
  let q := gaussianReal 0 1 (Icc (-a) a)
  have ha : 0 ≤ a := by unfold a meshThreshold; positivity
  have hL0 : 0 ≤ L := by linarith
  have hsL : 4 ≤ Real.sqrt L := by
    have hs := Real.sqrt_le_sqrt (show (4:ℝ)^2 ≤ L by norm_num; exact hlog)
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ)≤4)] at hs
  have hsa : a+1 ≤ Real.sqrt L := by
    have hs2 : Real.sqrt (2:ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hsa' : a ≤ (3/4:ℝ)*Real.sqrt L := by
      unfold a meshThreshold L
      nlinarith [Real.sqrt_nonneg (Real.log ((J:ℝ)+1))]
    linarith
  have htail := gaussian_tail_unit_interval ha
  have he : Real.exp (-L/2) = (Real.sqrt ((J:ℝ)+1))⁻¹ := by
    rw [show -L/2 = L*(-(1/2)) by ring,Real.exp_mul,show Real.exp L=(J:ℝ)+1 from Real.exp_log (by positivity),
      Real.rpow_neg (by positivity),Real.sqrt_eq_rpow]
  have htlower : (1/3:ℝ)*(Real.sqrt ((J:ℝ)+1))⁻¹ ≤ (gaussianReal 0 1 (Ioc a (a+1))).toReal := by
    rw [← he]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)).trans htail
    have hsq := Real.sq_sqrt hL0
    nlinarith
  have hcomp : Ioc a (a+1) ⊆ (Icc (-a) a)ᶜ := by
    intro x hx hc
    exact not_lt_of_ge hc.2 hx.1
  have hq1 : q ≤ 1 := by
    unfold q
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hqfinite : q ≠ ⊤ := ne_of_lt (hq1.trans_lt ENNReal.one_lt_top)
  have htail' := ENNReal.toReal_mono
    (ne_of_lt (measure_lt_top (gaussianReal 0 1) _)) (measure_mono (μ:=gaussianReal 0 1) hcomp)
  rw [measure_compl measurableSet_Icc (by finiteness),measure_univ,
    ENNReal.toReal_sub_of_le hq1 ENNReal.one_ne_top,ENNReal.toReal_one] at htail'
  let eps := (1/3:ℝ)*(Real.sqrt ((J:ℝ)+1))⁻¹
  have hq : q.toReal ≤ 1-eps := by unfold eps; linarith
  have hqexp : q.toReal ≤ Real.exp (-eps) :=
    hq.trans (by linarith [Real.add_one_le_exp (-eps)])
  have hjreal : (200:ℝ) ≤ J := by exact_mod_cast hJ
  have hsJ : 0 < Real.sqrt ((J:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hbig : 4 ≤ (J:ℝ)*eps := by
    have hs : 12 * Real.sqrt ((J:ℝ)+1) ≤ (J:ℝ) := by
      have hh : (J:ℝ)^2 ≥ 144 * ((J:ℝ)+1) := by nlinarith
      have hsq := Real.sq_sqrt (show (0:ℝ) ≤ (J:ℝ)+1 by positivity)
      nlinarith
    unfold eps
    rw [← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hsJ]
    linarith
  have hpow : q.toReal ^ J ≤ (1/4:ℝ) := calc
    q.toReal ^ J ≤ (Real.exp (-eps))^J := pow_le_pow_left₀ ENNReal.toReal_nonneg hqexp _
    _ = Real.exp (-(J:ℝ)*eps) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1/4:ℝ) := by
      rw [Real.exp_neg]
      rw [inv_eq_one_div]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith [Real.add_one_le_exp 4]
  change q^J ≤ (1/4:ℝ≥0∞)
  have hfinite : q^J ≠ ⊤ := ENNReal.pow_ne_top hqfinite
  apply (ENNReal.toReal_le_toReal hfinite (by norm_num)).mp
  rw [ENNReal.toReal_pow]
  simpa using hpow

end R256.Actual
