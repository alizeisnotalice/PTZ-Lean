import R210.RadialDiskKernel
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def fourthRoot(L:ℝ):ℝ:=Real.sqrt (Real.sqrt L)
lemma fourthRoot_sq {L:ℝ}(hL:0≤L):fourthRoot L^2=Real.sqrt L:=Real.sq_sqrt (Real.sqrt_nonneg L)
lemma fourthRoot_four {L:ℝ}(hL:0≤L):fourthRoot L^4=L:=by
  rw [show (4:ℕ)=2*2 by norm_num,pow_mul,fourthRoot_sq hL,Real.sq_sqrt hL]
lemma fourthRoot_pos {L:ℝ}(hL:0<L):0<fourthRoot L:=Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL)
lemma fourthRoot_ge_two {L:ℝ}(hL:16≤L):2≤fourthRoot L:=by
  have h4:=fourthRoot_four (by linarith:0≤L)
  by_contra! h
  have H:=pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by norm_num:4≠0)
  norm_num at H
  linarith
lemma fourthRoot_log {L:ℝ}(hL:0<L):Real.log (fourthRoot L)=Real.log L/4:=by
  have h:=Real.log_pow (fourthRoot L) 4
  rw [fourthRoot_four hL.le] at h
  norm_num at h
  linarith

lemma radial_input_bounds {K:ℝ}(hK:0<K)
    (hB:∀s:ℝ,1≤s→bessel1 s^2≤K/s) {L:ℝ}(hL:1≤L):
    (∫x:Plane,‖radialInput L x‖)≤bk*Real.sqrt K*L*Real.sqrt L∧
    (∫x:Plane,‖radialInput L x‖^4)≤bk*K^2*Real.log L:=by
  have hbkp:=bk_pos
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hSL:Real.sqrt L≤L:=Real.sqrt_le_iff.mpr ⟨hL0.le,by nlinarith⟩
  have hs1:1≤Real.sqrt L:=Real.one_le_sqrt.mpr hL
  have hs0:0<Real.sqrt L:=Real.sqrt_pos.mpr hL0
  have hLog:Real.log (L/Real.sqrt L)=Real.log L/2:=by rw [Real.log_div hL0.ne' hs0.ne',Real.log_sqrt hL0.le];ring
  have hI1:IntervalIntegrable (fun s:ℝ=>s* |bessel1 s|) volume (Real.sqrt L) L:=
    (continuous_id.mul bessel1_continuous.abs).intervalIntegrable _ _
  have hI4:IntervalIntegrable (fun s:ℝ=>s* |bessel1 s|^4) volume (Real.sqrt L) L:=
    (continuous_id.mul (bessel1_continuous.abs.pow 4)).intervalIntegrable _ _
  have HH1:=intervalIntegral.integral_mono_on hSL hI1 (continuous_const.intervalIntegrable _ _) (fun s hs=>by
    have hS:0<s:=hs0.trans_le hs.1
    have H:=hB s (hs1.trans hs.1)
    have H1:s*bessel1 s^2≤K:=by simpa [mul_comm] using (le_div_iff₀ hS).mp H
    have H2:(s* |bessel1 s|)^2≤K*L:=by
      rw [mul_pow,sq_abs,pow_two]
      nlinarith [mul_le_mul_of_nonneg_left H1 hS.le,mul_le_mul_of_nonneg_left hs.2 hK.le]
    have HH:s* |bessel1 s|≤Real.sqrt (K*L):=(Real.le_sqrt (by positivity) (by positivity)).2 H2
    rw [Real.sqrt_mul hK.le] at HH
    exact HH)
  have HH4:=intervalIntegral.integral_mono_on hSL hI4
    (pos_interval_integrable (continuousOn_const.mul pos_cont_inv) hs0 hSL) (fun s hs=>by
      have hS:0<s:=hs0.trans_le hs.1
      have H:=hB s (hs1.trans hs.1)
      have H1:=pow_le_pow_left₀ (sq_nonneg (bessel1 s)) H 2
      rw [div_pow,show (bessel1 s^2)^2=|bessel1 s|^4 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs]] at H1
      change s* |bessel1 s|^4≤K^2*s⁻¹
      rw [←div_eq_mul_inv]
      apply (le_div_iff₀ hS).mpr
      nlinarith [(le_div_iff₀ (pow_pos hS 2)).mp H1])
  rw [intervalIntegral.integral_const,smul_eq_mul] at HH1
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hs0 hL0,hLog] at HH4
  constructor
  · have Hm:=radial_input_moment L hL 1 (by norm_num)
    simp only [pow_one] at Hm
    rw [Hm]
    calc
      _≤bk*((L-Real.sqrt L)*(Real.sqrt K*Real.sqrt L)):=mul_le_mul_of_nonneg_left HH1 bk_pos.le
      _≤bk*(L*(Real.sqrt K*Real.sqrt L)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg L]) (by positivity)) bk_pos.le
      _=_:=by ring
  · rw [radial_input_moment L hL 4 (by norm_num)]
    exact (mul_le_mul_of_nonneg_left HH4 bk_pos.le).trans (by
      have H:=Real.log_nonneg hL
      nlinarith [mul_nonneg (show 0≤bk*K^2 by positivity) H])

lemma radial_main_lower {c C:ℝ}(hMoment:∀a b:ℝ,1≤a→a≤b→c*Real.log (b/a)-C≤∫s in a..b,bessel1 s^2)
    {L r:ℝ}(hL:1≤L)(hr:0<r)(hrs:r<Real.sqrt L):
    c*Real.log L/2-C≤radialMainIntegral L r:=by
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hSL:Real.sqrt L≤L:=Real.sqrt_le_iff.mpr ⟨hL0.le,by nlinarith⟩
  have hs1:1≤Real.sqrt L:=Real.one_le_sqrt.mpr hL
  have hs0:0<Real.sqrt L:=Real.sqrt_pos.mpr hL0
  have hLog:Real.log (L/Real.sqrt L)=Real.log L/2:=by rw [Real.log_div hL0.ne' hs0.ne',Real.log_sqrt hL0.le];ring
  have H:=hMoment (Real.sqrt L) L hs1 hSL
  rw [hLog] at H
  unfold radialMainIntegral
  have HH:c*Real.log L/2-C≤∫s in Real.sqrt L..L,bessel1 s^2:=by convert H using 1 <;> ring
  refine HH.trans ?_
  exact intervalIntegral.integral_mono_on hSL ((bessel1_continuous.pow 2).intervalIntegrable _ _)
    (radial_main_error_integrable hL hr hrs).1 (fun s hs=>by
      have hDen:=radial_den_pos hr hrs hs.1
      apply (le_div_iff₀ hDen).mpr
      nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (bessel1 s))])

lemma invsq_integral_exact {a b:ℝ}(ha:0<a)(hab:a≤b):
    (∫s in a..b,1/s^2)=a⁻¹-b⁻¹:=by
  have hD:∀s∈uIcc a b,HasDerivAt (fun s:ℝ=> -s⁻¹) (1/s^2) s:=by
    intro s hs
    rw [uIcc_of_le hab] at hs
    simpa only [neg_neg,one_div] using (hasDerivAt_inv (ha.trans_le hs.1).ne').neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (pos_interval_integrable pos_cont_inv_sq ha hab)]
  ring

lemma radial_error_upper {K:ℝ}(hK:0<K)
    (hB:∀s:ℝ,1≤s→bessel0 s^2≤K/s∧bessel1 s^2≤K/s)
    {L r:ℝ}(hL:16≤L)(hr:0<r)(hrT:r≤fourthRoot L):
    |radialErrorIntegral L r|≤2*K/Real.sqrt L:=by
  have hL1:1≤L:=by linarith
  have hL0:0<L:=by linarith
  have hT2:=fourthRoot_sq hL0.le
  have hT:=fourthRoot_ge_two hL
  have hs0:0<Real.sqrt L:=Real.sqrt_pos.mpr hL0
  have hs1:1≤Real.sqrt L:=Real.one_le_sqrt.mpr hL1
  have hSL:Real.sqrt L≤L:=Real.sqrt_le_iff.mpr ⟨hL0.le,by nlinarith⟩
  have hrs:r<Real.sqrt L:=by nlinarith [hT2]
  have hInt:IntervalIntegrable (fun s=>s*bessel0 s*bessel1 s/(s^2-r^2)) volume (Real.sqrt L) L:=
    (radial_main_error_integrable hL1 hr hrs).2
  have HH:=intervalIntegral.norm_integral_le_integral_norm (f:=fun s=>s*bessel0 s*bessel1 s/(s^2-r^2)) (μ:=volume) hSL
  rw [Real.norm_eq_abs] at HH
  unfold radialErrorIntegral
  refine HH.trans ?_
  have H:=intervalIntegral.integral_mono_on hSL hInt.norm
    (pos_interval_integrable (continuousOn_const.mul pos_cont_inv_sq) hs0 hSL) (fun s hs=>by
      have hS:0<s:=hs0.trans_le hs.1
      have hB1:=hB s (hs1.trans hs.1)
      have hDen:=radial_den_pos hr hrs hs.1
      have hD:s^2/2≤s^2-r^2:=by
        have H1:r^2≤fourthRoot L^2:=pow_le_pow_left₀ hr.le hrT 2
        have H2:fourthRoot L^2≤s^2/2:=by
          have h3:=pow_le_pow_left₀ hs0.le hs.1 2
          rw [Real.sq_sqrt hL0.le] at h3
          nlinarith [hT2,fourthRoot_four hL0.le]
        linarith
      have hProd:|bessel0 s| * |bessel1 s|≤K/s:=by
        nlinarith [sq_nonneg (|bessel0 s| - |bessel1 s|),sq_abs (bessel0 s),sq_abs (bessel1 s),hB1.1,hB1.2]
      change ‖s*bessel0 s*bessel1 s/(s^2-r^2)‖≤2*K*(1/s^2)
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hDen,abs_mul,abs_mul,abs_of_pos hS]
      have hNum:s* |bessel0 s| * |bessel1 s|≤K:=by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hProd hS.le).trans_eq (by field_simp [hS.ne'])
      refine (div_le_div_of_nonneg_right hNum hDen.le).trans ?_
      have HH:=div_le_div_of_nonneg_left hK.le (by positivity:0<s^2/2) hD
      convert HH using 1 <;> field_simp [hS.ne'] <;> ring)
  refine H.trans ?_
  rw [intervalIntegral.integral_const_mul,invsq_integral_exact hs0 hSL]
  have h:=inv_nonneg.mpr hL0.le
  rw [div_eq_mul_inv]
  nlinarith [mul_nonneg (show 0≤2*K by positivity) h]
end
end R210.Actual
