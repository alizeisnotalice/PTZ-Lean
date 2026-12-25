import R248.Lacunary
import R248.ActualIntervalPoincare

/-! Exact one-dimensional averaging receiver for the source's frozen
lacunary coefficients, with an arbitrary complex BMO centering constant.
This avoids assuming global oddness of the Riesz output. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset intervalIntegral
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def frozenLacunary (K:ℕ) (c:ℕ→ℝ) (z:ℝ):ℝ:=R248.Lacunary.lacunarySinSum K c z

theorem frozenLacunary_continuous (K:ℕ) (c:ℕ→ℝ):Continuous (frozenLacunary K c):=by
  unfold frozenLacunary R248.Lacunary.lacunarySinSum
  fun_prop

theorem frozenLacunary_odd (K:ℕ) (c:ℕ→ℝ) (z:ℝ):frozenLacunary K c (-z)= -frozenLacunary K c z:=by
  unfold frozenLacunary R248.Lacunary.lacunarySinSum
  simp only [mul_neg,Real.sin_neg,←Finset.sum_neg_distrib]

theorem paired_odd_integral {a:ℝ} (ha:0<a) {F:ℝ→ℝ} (hF:Continuous F)
    (hOdd:∀ t,F (-t)= -F t) (m:ℂ):
    ∫ t in Icc (-a) a,|F t|≤∫ t in Icc (-a) a,‖(F t:ℂ)-m‖:=by
  let J:=fun t:ℝ=>‖(F t:ℂ)-m‖
  let H:=fun t:ℝ=>|F t|
  have hJ:Continuous J:=((Complex.continuous_ofReal.comp hF).sub continuous_const).norm
  have hH:Continuous H:=hF.abs
  have hA:(-a:ℝ)≤a:=by linarith
  have hE:(∫ t in Icc (-a) a,J (-t))=(∫ t in Icc (-a) a,J t):=by
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hA,←intervalIntegral.integral_of_le hA]
    have he:=intervalIntegral.integral_comp_mul_left (a:=-a) (b:=a) (c:=-1) J (by norm_num)
    simp only [neg_one_mul,inv_neg,inv_one,neg_neg,one_smul,neg_smul] at he
    have hSym:(∫ t in a..(-a),J t)= -(∫ t in (-a)..a,J t):=intervalIntegral.integral_symm (-a) a
    rw [hSym,neg_neg] at he
    exact he
  have hPair:∀ t,2*H t≤J t+J (-t):=by
    intro t
    unfold H J
    rw [hOdd]
    have Heq:((F t:ℂ)-m)-(((-F t:ℝ):ℂ)-m)=(2:ℝ) • (F t:ℂ):=by
      push_cast
      simp [Complex.real_smul]
      ring
    have H:=norm_sub_le ((F t:ℂ)-m) (((-F t:ℝ):ℂ)-m)
    rw [Heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2),Complex.norm_real,Real.norm_eq_abs] at H
    exact H
  have hS:IsCompact (Icc (-a) a):=isCompact_Icc
  have hI:IntegrableOn J (Icc (-a) a):=hJ.continuousOn.integrableOn_compact hS
  have hI':IntegrableOn (fun t=>J (-t)) (Icc (-a) a):=(hJ.comp continuous_neg).continuousOn.integrableOn_compact hS
  have hIH:IntegrableOn H (Icc (-a) a):=hH.continuousOn.integrableOn_compact hS
  have hIntCmp:=integral_mono (hIH.const_mul 2) (hI.add hI') hPair
  rw [MeasureTheory.integral_const_mul] at hIntCmp
  have hAdd:=MeasureTheory.integral_add hI hI'
  change (∫ t in Icc (-a) a,(J+fun t=>J (-t)) t)=(∫ t in Icc (-a) a,J t)+(∫ t in Icc (-a) a,J (-t)) at hAdd
  rw [hAdd,hE] at hIntCmp
  change (∫ t in Icc (-a) a,H t)≤∫ t in Icc (-a) a,J t
  linarith

theorem lacunary_interval_scale {a:ℝ} (ha:0<a) (K:ℕ) (c:ℕ→ℝ):
    ∫ t in Icc (-a) a,|frozenLacunary K c (Real.pi/a*t)|=
      (2*a)*R248.Lacunary.normAvg (fun z=>|frozenLacunary K c z|):=by
  have hR:0<Real.pi/a:=div_pos Real.pi_pos ha
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -a≤a)]
  have H:=intervalIntegral.integral_comp_mul_left (a:=-a) (b:=a) (c:=Real.pi/a)
    (fun z=>|frozenLacunary K c z|) hR.ne'
  rw [H,smul_eq_mul,show (Real.pi/a)*(-a)= -Real.pi by field_simp [ha.ne'] <;> ring,
    show (Real.pi/a)*a=Real.pi by field_simp [ha.ne']]
  unfold R248.Lacunary.normAvg
  field_simp [ha.ne',Real.pi_pos.ne']
  ring

theorem intervalProb_lacunary_lower {a:ℝ} (ha:0<a) (ha1:a≤1)
    (K:ℕ) (c:ℕ→ℝ) {c₀ C₀ E:ℝ} (hc₀:0<c₀) (hC₀:0<C₀) (hE:0≤E)
    (hlo:∀ k∈range K,c₀≤c k) (hhi:∀ k∈range K,c k≤C₀)
    (G:ℝ→ℂ) (m:ℂ) (hI:Integrable G intervalProb)
    (hApprox:∀ᵐ t ∂intervalProb,|t|≤a→‖G t-(frozenLacunary K c (Real.pi/a*t):ℂ)‖≤E):
    a*((c₀^3/(Real.sqrt 6*C₀^2))*Real.sqrt K-E)≤∫ t,‖G t-m‖ ∂intervalProb:=by
  let S:=Icc (-a) a
  let H:=fun t:ℝ=>frozenLacunary K c (Real.pi/a*t)
  let J:=fun t:ℝ=>‖G t-m‖
  have hJ:Integrable J intervalProb:=(hI.sub (integrable_const _)).norm
  have hS:MeasurableSet S:=measurableSet_Icc
  have hSub:S⊆intervalI:=fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hH:Continuous H:=(frozenLacunary_continuous K c).comp (continuous_const.mul continuous_id)
  have hOdd:∀ t,H (-t)= -H t:=by intro t;unfold H;rw [mul_neg,frozenLacunary_odd]
  have hH1:IntegrableOn (fun t=>‖(H t:ℂ)-m‖) S:=((Complex.continuous_ofReal.comp hH).sub continuous_const).norm.continuousOn.integrableOn_compact isCompact_Icc
  have hJR:IntegrableOn J intervalI:=by
    rw [intervalProb_eq] at hJ
    exact (integrable_smul_measure (by norm_num : (1/2:ℝ≥0∞)≠0) (by norm_num)).mp hJ
  have hAE:∀ᵐ t ∂volume.restrict S,‖(H t:ℂ)-m‖≤J t+E:=by
    have Hmeas:volume.restrict S≤volume.restrict intervalI:=Measure.restrict_mono hSub le_rfl
    have hAr:∀ᵐ t ∂volume.restrict intervalI,|t|≤a→‖G t-(H t:ℂ)‖≤E:=by
      rw [intervalProb_eq] at hApprox
      exact (Measure.ae_smul_measure_iff (by norm_num : (1/2:ℝ≥0∞)≠0)).mp hApprox
    filter_upwards [ae_mono Hmeas hAr,ae_restrict_mem hS] with t ht hts
    have hT:=ht (abs_le.mpr hts)
    have Heq:(H t:ℂ)-m=(G t-m)- (G t-(H t:ℂ)):=by ring
    rw [Heq]
    exact (norm_sub_le _ _).trans (add_le_add_left hT _)
  have Hcmp:∫ t in S,‖(H t:ℂ)-m‖≤∫ t in S,J t+E:=
    integral_mono_ae hH1 ((hJR.mono_set hSub).add (integrable_const E)) hAE
  have Hbase:=paired_odd_integral ha hH hOdd m
  have Hscale:=lacunary_interval_scale ha K c
  have Hlac:=R248.Lacunary.lacunary_L1_lower hc₀ hC₀ hlo hhi
  have Hlow: (2*a)*((c₀^3/(Real.sqrt 6*C₀^2))*Real.sqrt K)≤∫ t in S,|H t|:=by
    have HH:=mul_le_mul_of_nonneg_left Hlac (by positivity : 0≤2*a)
    change _≤(2*a)*R248.Lacunary.normAvg (fun z=>|frozenLacunary K c z|) at HH
    simpa only [←Hscale] using HH
  have Hv:∫ t in S,J t+E=(∫ t in S,J t)+(2*a)*E:=by
    rw [MeasureTheory.integral_add (hJR.mono_set hSub) (integrable_const _),MeasureTheory.integral_const,Measure.real,Measure.restrict_apply_univ]
    unfold S
    rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
    ring
  rw [Hv] at Hcmp
  have HB:∫ t in S,J t≤∫ t in intervalI,J t:=
    integral_mono_measure (Measure.restrict_mono hSub le_rfl) (Eventually.of_forall fun _=>norm_nonneg _) hJR
  rw [intervalProb_integral_eq]
  change _≤(1/2:ℝ)*∫ t in intervalI,J t
  linarith [(Hlow.trans Hbase).trans Hcmp,HB]

end
end R248.Actual
