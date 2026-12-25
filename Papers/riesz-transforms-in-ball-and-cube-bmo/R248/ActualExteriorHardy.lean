import R248.ActualIntervalBoundary
import R248.ActualHardySchur

/-! Combine the actual physical boundary estimates with the positive
Schur column receiver. The right exterior half of the interval Hardy
estimate is obtained in the true (t,a,z) variables. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

def gShift (q:ℝ→ℂ) (z:ℝ):ℝ:=‖shiftedInput q z‖

theorem gShift_nonneg (q:ℝ→ℂ) (z:ℝ):0≤gShift q z:=norm_nonneg _
theorem gShift_measurable {q:ℝ→ℂ} (hq:Measurable q):Measurable (gShift q):=
  ((hq.comp (measurable_const.sub measurable_id)).indicator measurableSet_Icc).norm

theorem gShift_sq_integrable {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,‖q y‖≤M):
    IntegrableOn (fun z=>gShift q z^2) (Ioi 0):=by
  have hI:IntegrableOn (fun z=>‖q (1-z)‖^2) (Icc (0:ℝ) 2):=by
    letI:IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 2):Measure ℝ):=⟨by
      rw [Measure.restrict_apply_univ,volume_Icc];exact ENNReal.ofReal_lt_top⟩
    apply (integrable_const (M^2)).mono' (((hq.comp (measurable_const.sub measurable_id)).norm).pow_const (2:ℕ)).aestronglyMeasurable
    exact Eventually.of_forall fun z=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (hbd _) _
  apply (hI.integrable_indicator measurableSet_Icc).restrict.congr
  filter_upwards with z
  unfold gShift shiftedInput
  by_cases hz:z∈Icc (0:ℝ) 2 <;> simp [hz]

theorem shift_weight_integral (q:ℝ→ℂ) (c:ℝ):
    (∫ z in Ioi 0,Real.exp (-c*z)*gShift q z)=∫ z in Icc (0:ℝ) 2,Real.exp (-c*z)*‖q (1-z)‖:=by
  have H:(fun z=>Real.exp (-c*z)*gShift q z)=
      (Icc (0:ℝ) 2).indicator (fun z=>Real.exp (-c*z)*‖q (1-z)‖):=by
    funext z
    unfold gShift shiftedInput
    by_cases hz:z∈Icc (0:ℝ) 2 <;> simp [hz]
  rw [H,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have he:Ioi (0:ℝ)∩Icc 0 2=Ioc 0 2 := by
    ext z;constructor
    · rintro ⟨h1,h2⟩;exact ⟨h1,h2.2⟩
    · rintro ⟨h1,h2⟩;exact ⟨h1,⟨h1.le,h2⟩⟩
  rw [inter_comm,he,integral_Icc_eq_integral_Ioc]

theorem sqrt_rate {a t:ℝ} (ha:0<a) (ht:0<t):
    Real.sqrt (a/(4*t))=Real.sqrt a/(2*Real.sqrt t):=by
  rw [Real.sqrt_div ha.le,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
    show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]

def hardyExteriorConstant:ℝ:=2/(Real.sqrt Real.pi*boundaryWeightConstant)
theorem hardyExteriorConstant_pos:0 < hardyExteriorConstant:=by
  unfold hardyExteriorConstant
  have :=boundaryWeightConstant_pos
  positivity

theorem exterior_coeff_identity {t a:ℝ} (ht:0<t) (ha:0<a):
    (2*intervalPref t*a/t*Real.exp (-a^2/(4*t)))^2/
      (boundaryWeightConstant*(Real.sqrt t/a)*Real.exp (-a^2/(4*t)))*
      (Real.sqrt Real.pi/Real.sqrt (a/(4*t)))=
      hardyExteriorConstant*(a^2*Real.sqrt a*t^(-3:ℝ)*Real.exp (-a^2/(4*t))):=by
  rw [intervalPref_sqrt ht,sqrt_rate ha ht]
  unfold hardyExteriorConstant
  rw [show (-3:ℝ)= -(3:ℕ) by norm_num,Real.rpow_neg ht.le,Real.rpow_natCast]
  have hsT:0<Real.sqrt t:=Real.sqrt_pos.mpr ht
  have hsA:0<Real.sqrt a:=Real.sqrt_pos.mpr ha
  have hsπ:0<Real.sqrt Real.pi:=Real.sqrt_pos.mpr Real.pi_pos
  rw [show 2*(1/(2*Real.sqrt Real.pi*Real.sqrt t))*a/t*Real.exp (-a^2/(4*t))=
    a*Real.exp (-a^2/(4*t))/(Real.sqrt Real.pi*Real.sqrt t*t) by ring]
  rw [div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt ht.le]
  field_simp [ha.ne',ht.ne',hsT.ne',hsA.ne',hsπ.ne',boundaryWeightConstant_pos.ne',Real.exp_ne_zero,Real.pi_pos.ne']
  ring_nf
  field_simp [ha.ne',ht.ne',hsT.ne',hsA.ne',hsπ.ne',boundaryWeightConstant_pos.ne',Real.exp_ne_zero,Real.pi_pos.ne']
  ring_nf
  rw [Real.sq_sqrt ha.le]
  ring

theorem hardyColumn_factor {a t z:ℝ} (ha:0<a) (ht:0<t) (g:ℝ→ℝ):
    hardyColumn z a t*g z^2=
      (a^2*Real.sqrt a*t^(-3:ℝ)*Real.exp (-a^2/(4*t)))*
      (Real.exp (-(a/(4*t))*z)*Real.sqrt z*g z^2):=by
  unfold hardyColumn inverseGammaClock
  rw [show -(2:ℝ)-1= -3 by norm_num,
    show -(a*(a+z)/4)/t= -a^2/(4*t)+(-(a/(4*t))*z) by ring,Real.exp_add]
  ring

theorem exteriorHardy_pointwise {t a:ℝ} (ht:0<t) (ht1:t≤1) (ha:Real.sqrt t≤a)
    {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,‖q y‖≤M):
    ‖intervalHeatGrad t q (1+a)‖^2/intervalW t (1+a)≤
      hardyExteriorConstant*∫ z in Ioi 0,hardyColumn z a t*gShift q z^2:=by
  let g:=gShift q
  let c:=a/(4*t)
  let D:=2*intervalPref t*a/t*Real.exp (-a^2/(4*t))
  let W:=boundaryWeightConstant*(Real.sqrt t/a)*Real.exp (-a^2/(4*t))
  let I:=∫ z in Ioi 0, Real.exp (-c*z)*g z
  let J:=∫ z in Ioi 0,Real.exp (-c*z)*Real.sqrt z*g z^2
  have ha0:0<a:=(Real.sqrt_pos.mpr ht).trans_le ha
  have hc:0<c:=by dsimp [c];positivity
  have hD:0≤D:=by dsimp [D];have :=intervalPref_pos ht;positivity
  have hW:0<W:=by dsimp [W];have :=boundaryWeightConstant_pos;positivity
  have hI:0≤I:=integral_nonneg fun z=>mul_nonneg (Real.exp_nonneg _) (gShift_nonneg q z)
  have hg2:=gShift_sq_integrable hq hM hbd
  have hdir:=exteriorDerivative_upper ht ha hq hM hbd
  have hbound:‖intervalHeatGrad t q (1+a)‖≤D*I:=by
    convert hdir using 1
    dsimp [D,I,c,g]
    rw [shift_weight_integral]
    simp only [neg_div,neg_mul]
    congr 2
    congr 1
    funext z
    congr 2
    ring
  have hweight : W ≤ intervalW t (1+a):=exteriorWeight_lower ht ht1 ha
  have hCS : (I)^2 ≤ (Real.sqrt Real.pi/Real.sqrt c)*J:=
    actual_weighted_Cauchy hc (gShift_measurable hq) (gShift_nonneg q) hg2
  calc
    _≤(D*I)^2/W:=by
      apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (intervalW_pos ht _).le).trans
      exact div_le_div_of_nonneg_left (sq_nonneg _) hW hweight
    _=D^2/W*(I)^2 := by ring
    _≤D^2/W*((Real.sqrt Real.pi/Real.sqrt c)*J):=
      mul_le_mul_of_nonneg_left hCS (div_nonneg (sq_nonneg _) hW.le)
    _=(D^2/W*(Real.sqrt Real.pi/Real.sqrt c))*J:=by ring
    _=_:=by
      rw [show D^2/W*(Real.sqrt Real.pi/Real.sqrt c)=_ from exterior_coeff_identity ht ha0]
      simp_rw [hardyColumn_factor ha0 ht (gShift q),integral_const_mul]
      dsimp [J,c,g]
      ring


theorem hardyColumn_times_gShift_integrable {t a:ℝ} (ht:0<t) (ha:0<a)
    {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,‖q y‖≤M):
    IntegrableOn (fun z=>hardyColumn z a t*gShift q z^2) (Ioi 0):=by
  let c:=a/(4*t)
  have hc:0<c:=by dsimp [c];positivity
  have hR:=weightedCSRight_memLp hc (gShift_measurable hq) (gShift_sq_integrable hq hM hbd)
  have hR2:=hR.integrable_norm_pow (by norm_num:2≠0)
  have hI:IntegrableOn (fun z=>Real.exp (-c*z)*Real.sqrt z*gShift q z^2) (Ioi 0):=by
    apply hR2.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    change ‖weightedCSRight c (gShift q) z‖^2=_
    rw [Real.norm_eq_abs,sq_abs,weightedCSRight_sq hz]
  apply (hI.const_mul (a^2*Real.sqrt a*t^(-3:ℝ)*Real.exp (-a^2/(4*t)))).congr
  exact Eventually.of_forall fun z=>(hardyColumn_factor ha ht (gShift q)).symm

theorem exteriorHardy_lintegral_bound {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,‖q y‖≤M):
    ∫⁻ p:ℝ×ℝ, ENNReal.ofReal (if p.2≤1 ∧ Real.sqrt p.2≤p.1 then
      ‖intervalHeatGrad p.2 q (1+p.1)‖^2/intervalW p.2 (1+p.1) else 0)
      ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))≤
      (ENNReal.ofReal hardyExteriorConstant*48)*∫⁻ z in Ioi 0,ENNReal.ofReal (gShift q z)^2:=by
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  let ν:=μ.prod μ
  let F:ℝ×ℝ→ℝ≥0∞:=fun p=>∫⁻ z in Ioi 0,ENNReal.ofReal (hardyColumn z p.1 p.2)*ENNReal.ofReal (gShift q z)^2
  have hF:Measurable F:=by
    have hm:(Measurable (fun p:(ℝ×ℝ)×ℝ=>hardyColumn p.2 p.1.1 p.1.2)):=
      hardyColumn_joint_measurable.comp (measurable_snd.prodMk measurable_fst)
    exact (hm.ennreal_ofReal.mul (((gShift_measurable hq).comp measurable_snd).ennreal_ofReal.pow_const (2:ℕ))).lintegral_prod_right' (ν:=μ)
  calc
    _≤∫⁻ p:ℝ×ℝ,ENNReal.ofReal hardyExteriorConstant*F p ∂ν:=by
      apply lintegral_mono_ae
      filter_upwards [((Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae (ae_restrict_mem measurableSet_Ioi)),
        ((Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae (ae_restrict_mem measurableSet_Ioi))] with p hp1 hp2
      by_cases H:p.2≤1∧Real.sqrt p.2≤p.1
      · rw [if_pos H]
        have hpoint:=exteriorHardy_pointwise hp2 H.1 H.2 hq hM hbd
        apply (ENNReal.ofReal_le_ofReal hpoint).trans
        rw [ENNReal.ofReal_mul hardyExteriorConstant_pos.le]
        apply mul_le_mul_left'
        have hpos:0≤ᵐ[μ] (fun z=>hardyColumn z p.1 p.2*gShift q z^2):=
          Eventually.of_forall fun z=>mul_nonneg (hardyColumn_nonneg (le_of_lt hp1) (le_of_lt hp2)) (sq_nonneg _)
        rw [ofReal_integral_eq_lintegral_ofReal (hardyColumn_times_gShift_integrable hp2 hp1 hq hM hbd) hpos]
        apply le_of_eq
        apply lintegral_congr
        intro z
        rw [ENNReal.ofReal_mul (hardyColumn_nonneg (le_of_lt hp1) (le_of_lt hp2)),ENNReal.ofReal_pow (gShift_nonneg q z)]
      · simp [H]
    _=ENNReal.ofReal hardyExteriorConstant*∫⁻ p,F p ∂ν:=lintegral_const_mul _ hF
    _≤_:=by rw [mul_assoc];exact mul_le_mul_left' (hardyColumn_receiver (gShift_measurable hq)) _

end
end R248.Actual
