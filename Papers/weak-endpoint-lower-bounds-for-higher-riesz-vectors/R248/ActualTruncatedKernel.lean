import R248.ActualHeatClock

/-! The actual spatial truncated heat integral and its exact Riesz
multiplier. All integrals are Lebesgue; no kernel identity is assumed. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def timeWeight (t:ℝ):ℝ:= -(Real.sqrt Real.pi)⁻¹*t^(-(1:ℝ)/2)
def timeKernel {d:ℕ} (j:Fin d) (t:ℝ) (x:Space d):ℂ:=
  (timeWeight t:ℂ)*gradHeatComplex t j x

def truncatedKernel {d:ℕ} (j:Fin d) (a b:ℝ) (x:Space d):ℂ:=
  ∫ t in Icc a b,timeKernel j t x

theorem timeKernel_measurable {d:ℕ} (j:Fin d):
    Measurable (fun z:ℝ×Space d=>timeKernel j z.1 z.2):=by
  have hReal:Measurable (fun z:ℝ×Space d=>gradHeatReal z.1 j z.2):=by
    unfold gradHeatReal heatReal
    apply Measurable.mul
    · have h1:Measurable (fun z:ℝ×Space d=>z.2 j):= ((EuclideanSpace.proj j : Space d →L[ℝ] ℝ).measurable.comp measurable_snd)
      have h2:Measurable (fun z:ℝ×Space d=>2*z.1):=measurable_const.mul measurable_fst
      exact h1.neg.div h2
    · apply Measurable.mul
      · exact ((measurable_const.mul measurable_fst : Measurable (fun z:ℝ×Space d=>(4*Real.pi)*z.1)).pow_const _)
      · exact Real.continuous_exp.measurable.comp
          (((continuous_norm.measurable.comp measurable_snd).pow_const (2:ℕ)).neg.div
            (measurable_const.mul measurable_fst))
  have hW:Measurable timeWeight:=by unfold timeWeight;exact measurable_const.mul (measurable_id.pow_const _)
  exact (Complex.measurable_ofReal.comp (hW.comp measurable_fst)).mul (Complex.measurable_ofReal.comp hReal)

theorem timeKernel_slice_integrable {d:ℕ} (j:Fin d) {t:ℝ} (ht:0<t):
    Integrable (timeKernel j t):=
  (gradHeatComplex_integrable t ht j).const_mul _

theorem gradHeatReal_wider_bound {d:ℕ} (j:Fin d) {t:ℝ} (ht:0<t) (x:Space d):
    ‖gradHeatReal t j x‖≤R245.heatDKEnvelope d t*heatReal (2*t) x:=by
  rw [gradHeatReal_eq_product t ht j,heatReal_eq_product (2*t) (by positivity),Real.norm_eq_abs]
  exact R245.heatDK_wider_bound t ht j _ 0

theorem gradHeat_real_integral_bound {d:ℕ} (j:Fin d) {t:ℝ} (ht:0<t):
    ∫ x,‖gradHeatComplex t j x‖≤R245.heatDKEnvelope d t:=by
  calc
    _≤∫ x,R245.heatDKEnvelope d t*heatReal (2*t) x:=by
      apply integral_mono (gradHeatComplex_integrable t ht j).norm ((heatReal_integrable (d:=d) (2*t) (by positivity)).const_mul _)
      intro x
      change ‖(gradHeatReal t j x:ℂ)‖≤_
      rw [Complex.norm_real]
      exact gradHeatReal_wider_bound j ht x
    _=_:=by rw [integral_const_mul,heatReal_mass (2*t) (by positivity),mul_one]

theorem gradHeat_real_sup_bound {d:ℕ} (j:Fin d) {t:ℝ} (ht:0<t) (x:Space d):
    ‖gradHeatComplex t j x‖≤R245.heatDKEnvelope d t*R245.heatPref d (2*t):=by
  rw [gradHeatComplex,Complex.norm_real,gradHeatReal_eq_product t ht j]
  have H:=R245.heatDK_sup_bound t ht j (EuclideanSpace.measurableEquiv (Fin d) x) 0
  rw [←ofReal_norm_eq_enorm] at H
  have hpos:0≤R245.heatDKEnvelope d t*R245.heatPref d (2*t):=by
    have h1:=R245.heatDKEnvelope_pos d ht
    have h2:=R245.heatPref_pos d (show 0<2*t by positivity)
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hpos).mp H

theorem heatPref_continuousOn {d:ℕ}:ContinuousOn (R245.heatPref d) (Ioi 0):=by
  unfold R245.heatPref
  apply ContinuousOn.rpow_const (by fun_prop)
  intro t ht
  exact Or.inl (by have h:0<t:=ht;positivity)

theorem heatDKEnvelope_continuousOn {d:ℕ}:
    ContinuousOn (R245.heatDKEnvelope d) (Ioi 0):=by
  unfold R245.heatDKEnvelope
  have ht : MapsTo (fun t:ℝ=>2*t) (Ioi 0) (Ioi 0):=by
    intro t ht;have h:0<t:=ht;change 0<2*t;positivity
  have hpref2:= (heatPref_continuousOn (d:=d)).comp (show ContinuousOn (fun t:ℝ=>2*t) (Ioi 0) by fun_prop) ht
  apply ContinuousOn.mul
  · apply (heatPref_continuousOn (d:=d)).div hpref2
    intro t ht
    exact (R245.heatPref_pos d (show 0<2*t by have h:0<t:=ht;positivity)).ne'
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    have h:0<t:=ht
    positivity

theorem timeWeight_continuousOn:ContinuousOn timeWeight (Ioi 0):=by
  unfold timeWeight
  exact continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht=>Or.inl (ne_of_gt ht)))

theorem kernelEnvelope_integrable {d:ℕ} {a b:ℝ} (ha:0<a):
    IntegrableOn (fun t=>‖timeWeight t‖*R245.heatDKEnvelope d t) (Icc a b):=by
  have H:=timeWeight_continuousOn.norm.mul (heatDKEnvelope_continuousOn (d:=d))
  exact (H.mono (fun t ht=>lt_of_lt_of_le ha ht.1)).integrableOn_compact isCompact_Icc

theorem kernelSupEnvelope_integrable {d:ℕ} {a b:ℝ} (ha:0<a):
    IntegrableOn (fun t=>‖timeWeight t‖*(R245.heatDKEnvelope d t*R245.heatPref d (2*t))) (Icc a b):=by
  have hmap:MapsTo (fun t:ℝ=>2*t) (Ioi 0) (Ioi 0):=by
    intro t ht;have h:0<t:=ht;change 0<2*t;positivity
  have hpref2:= (heatPref_continuousOn (d:=d)).comp (show ContinuousOn (fun t:ℝ=>2*t) (Ioi 0) by fun_prop) hmap
  have H:=timeWeight_continuousOn.norm.mul ((heatDKEnvelope_continuousOn (d:=d)).mul hpref2)
  exact (H.mono (fun t ht=>lt_of_lt_of_le ha ht.1)).integrableOn_compact isCompact_Icc

theorem timeKernel_integrable_prod {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a):
    Integrable (fun z:ℝ×Space d=>timeKernel j z.1 z.2) ((volume.restrict (Icc a b)).prod volume):=by
  apply (integrable_prod_iff (timeKernel_measurable j).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact timeKernel_slice_integrable j (lt_of_lt_of_le ha ht.1)
  · apply (kernelEnvelope_integrable (d:=d) ha).mono'
      ((timeKernel_measurable j).stronglyMeasurable.norm.integral_prod_right' (ν:=volume)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hp:0<t:=lt_of_lt_of_le ha ht.1
    have hn:0≤∫ x,‖timeKernel j t x‖:=integral_nonneg (fun _=>norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    simp_rw [timeKernel,norm_mul,Complex.norm_real,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (gradHeat_real_integral_bound j hp) (norm_nonneg _)

theorem truncatedKernel_integrable {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a):
    Integrable (truncatedKernel j a b):=(timeKernel_integrable_prod j ha).integral_prod_right

theorem truncatedKernel_measurable {d:ℕ} (j:Fin d) (a b:ℝ):
    Measurable (truncatedKernel j a b):=
  ((timeKernel_measurable j).stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Icc a b))).measurable

theorem truncatedKernel_sup {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a):
    ∀ x,‖truncatedKernel j a b x‖≤∫ t in Icc a b,‖timeWeight t‖*(R245.heatDKEnvelope d t*R245.heatPref d (2*t)):=by
  intro x
  unfold truncatedKernel
  apply norm_integral_le_of_norm_le (kernelSupEnvelope_integrable (d:=d) ha)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [timeKernel,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (gradHeat_real_sup_bound j (lt_of_lt_of_le ha ht.1) x) (norm_nonneg _)

theorem truncatedKernel_fourier {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a) (ξ:Space d):
    𝓕 (truncatedKernel j a b) ξ=truncatedMultiplier j (Icc a b) ξ:=by
  let p:Space d→ℂ:=fun x=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)
  have hp:∀ x,‖p x‖=1:=by intro x;unfold p;rw [Complex.norm_exp];simp
  have hpM:Measurable p:=by unfold p;fun_prop
  have HP:Integrable (fun z:ℝ×Space d=>p z.2*timeKernel j z.1 z.2) ((volume.restrict (Icc a b)).prod volume):=
    (timeKernel_integrable_prod j ha).bdd_mul (hpM.comp measurable_snd).aestronglyMeasurable ⟨1,fun z=> (hp z.2).le⟩
  rw [Real.fourierIntegral_eq']
  change (∫ x,p x*(∫ t in Icc a b,timeKernel j t x))=_
  simp_rw [←integral_const_mul]
  rw [←integral_integral_swap HP]
  have he:∀ t∈Icc a b,(∫ x,p x*timeKernel j t x)=
      (-(Real.sqrt Real.pi)⁻¹*(2*Real.pi)*Complex.I*(ξ j:ℂ)) *
      (heatClock (clockRate ξ) t:ℂ):=by
    intro t ht
    have ht0:0<t:=lt_of_lt_of_le ha ht.1
    unfold timeKernel
    simp_rw [show ∀ x,p x*((timeWeight t:ℂ)*gradHeatComplex t j x)=
      (timeWeight t:ℂ)*(p x*gradHeatComplex t j x) from fun x=>by ring,integral_const_mul]
    have H:𝓕 (gradHeatComplex t j) ξ=∫ x,p x*gradHeatComplex t j x:=by
      rw [Real.fourierIntegral_eq']
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul,p,Real.fourierChar_apply]
    rw [←H,gradHeatComplex_fourier t ht0 j ξ]
    unfold heatClock clockRate timeWeight
    push_cast
    rw [show -(4*(Real.pi:ℂ)^2*(‖ξ‖:ℂ)^2*(t:ℂ))= -4*(Real.pi:ℂ)^2*(t:ℂ)*(‖ξ‖:ℂ)^2 by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc he,integral_const_mul]
  have HH:(∫ t in Icc a b, (heatClock (clockRate ξ) t:ℂ))=((∫ t in Icc a b, heatClock (clockRate ξ) t:ℝ):ℂ):=integral_complex_ofReal
  rw [HH]
  unfold truncatedMultiplier multiplier clockTheta clockFactor
  by_cases hz:ξ=0
  · simp [hz]
  · have hn:‖ξ‖≠0:=norm_ne_zero_iff.mpr hz
    push_cast
    have H:(↑‖ξ‖:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hn
    field_simp [H,show (↑(Real.sqrt Real.pi):ℂ)≠0 from Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']
    <;> ring

theorem truncatedKernel_fourier_norm_le {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a) (ξ:Space d):
    ‖𝓕 (truncatedKernel j a b) ξ‖≤1:=by
  rw [truncatedKernel_fourier j ha]
  exact truncatedMultiplier_norm_le j measurableSet_Icc (fun t ht=>lt_of_lt_of_le ha ht.1) ξ

theorem physical_clockTruncatedRiesz {d:ℕ} (j:Fin d) (n:ℕ) {f:Space d→ℂ}
    (hf:Integrable f) (hfM:Measurable f) (hf2:MemLp f 2 volume):
    ∃ hconv:MemLp (convolution (truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1)) f) 2 volume,
      hconv.toLp _=clockTruncatedRiesz j n (hf2.toLp f):=by
  let a:ℝ:=1/((n:ℝ)+1)
  let b:ℝ:=(n:ℝ)+1
  have ha:0<a:=by dsimp [a];positivity
  obtain ⟨hconv,H⟩:=actual_convolution_eq_multiplier
    (truncatedKernel_integrable j (b:=b) ha) (truncatedKernel_measurable j a b)
    hf hfM hf2 (truncatedKernel_sup j (b:=b) ha) (truncatedKernel_fourier_norm_le j (b:=b) ha)
  refine ⟨hconv,H.trans ?_⟩
  apply congrArg (R493.actualFourierL2 d).symm
  apply Lp.ext
  filter_upwards [frequencyMultiply_ae (𝓕 (truncatedKernel j a b)) _ _ (R493.actualFourierL2 d (hf2.toLp f)),
    frequencyMultiply_ae (truncatedMultiplier j (clockWindow n)) _ _ (R493.actualFourierL2 d (hf2.toLp f))] with ξ h1 h2
  rw [h1,h2,truncatedKernel_fourier j ha]
  rfl

end
end R248.Actual
