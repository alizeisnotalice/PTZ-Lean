import R248.ActualSphereWindow
import R248.ActualSpherePolarIntegrability
import R248.ActualShellResponse
import R248.ActualShellLargeDimension
import R248.ActualLacunaryReceiver
import R248.ActualFullNorm
namespace R248.Actual
open Real MeasureTheory Filter Set Finset Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000

local instance ballLowerSphereProb (d:ℕ) [Fact (0<d)]:IsProbabilityMeasure (sphereProb d):=sphereProb_probability Fact.out

-- Actual coordinate density and unweighted oddness receiver.
theorem sphereWindow_lacunary_lower {d:ℕ} (hd:64≤d) (i:Fin d)
    (K:ℕ) (c:ℕ→ℝ) {a A E:ℝ} (ha:0<a) (hA:0<A) (hE:0≤E)
    (hc0:∀ k∈range K,a≤c k) (hc1:∀ k∈range K,c k≤A)
    (G:UnitSphere d→ℂ) (m:ℂ) (hG:Integrable (fun u=>‖G u-m‖) (sphereProb d))
    (hApprox:∀ u:UnitSphere d, |Real.sqrt (d:ℝ)*u.1 i|≤Real.pi →
      ‖G u-(((1-(Real.sqrt (d:ℝ)*u.1 i)^2/(d:ℝ))*
        frozenLacunary K c (Real.sqrt (d:ℝ)*u.1 i)):ℝ)‖≤E):
    sphereDensityConst*Real.pi*((a^3/(Real.sqrt 6*A^2))*Real.sqrt K/2-E)≤
      ∫ u,‖G u-m‖ ∂sphereProb d :=by
  let I:=Icc (-Real.pi) Real.pi
  let F:=fun z:ℝ=>(1-z^2/(d:ℝ))*frozenLacunary K c z
  let J:=fun z:ℝ=>‖(F z:ℂ)-m‖
  let f:=I.indicator (fun z=>max (J z-E) 0)
  have hdR:(64:ℝ)≤d:=by exact_mod_cast hd
  have hF:Continuous F:=by unfold F;exact (continuous_const.sub (continuous_id.pow 2 |>.div_const _)).mul (frozenLacunary_continuous K c)
  have hOdd:∀ z,F (-z)= -F z:=by intro z;unfold F;rw [neg_sq,frozenLacunary_odd];ring
  have hJ:Continuous J:=((Complex.continuous_ofReal.comp hF).sub continuous_const).norm
  have hf0:∀ z,0≤f z:=by intro z;exact indicator_nonneg (fun _ _=>le_max_right _ _) _
  have hfM:Measurable f:=((hJ.sub continuous_const).max continuous_const).measurable.indicator measurableSet_Icc
  have hFC:Continuous (fun z:ℝ=>max (J z-E) 0):=(hJ.sub continuous_const).max continuous_const
  obtain ⟨M,hM⟩:=(show IsCompact I from isCompact_Icc).exists_bound_of_continuousOn hFC.continuousOn
  have hM0:0≤M:=(norm_nonneg _).trans (hM 0 ⟨by linarith [Real.pi_pos],Real.pi_pos.le⟩)
  have hfBound:∀ z,‖f z‖≤M:=by
    intro z
    by_cases hz:z∈I
    · rw [show f z=max (J z-E) 0 from indicator_of_mem hz _]
      exact hM z hz
    · rw [show f z=0 from indicator_of_notMem hz _,norm_zero]
      exact hM0
  have hInt:=sphereScaledCoord_window_lower hd i hfM hf0 hfBound
  have hfi:IntegrableOn f I:=by
    letI:IsFiniteMeasure (volume.restrict I:Measure ℝ):=⟨by rw [Measure.restrict_apply_univ];exact isCompact_Icc.measure_lt_top⟩
    exact (integrable_const (μ:=volume.restrict I) M).mono' hfM.aestronglyMeasurable (Eventually.of_forall hfBound)
  have hJL:∫ z in I,J z-E=(∫ z in I,J z)-2*Real.pi*E:=by
    rw [integral_sub (hJ.continuousOn.integrableOn_compact isCompact_Icc) (integrable_const _),integral_const,
      measureReal_restrict_apply_univ,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),smul_eq_mul]
    ring
  have hFcmp:∫ z in I,J z-E≤∫ z in I,f z:=by
    apply setIntegral_mono_on ((hJ.continuousOn.integrableOn_compact isCompact_Icc).sub (integrable_const _)) hfi measurableSet_Icc
    intro z hz
    change J z-E≤I.indicator (fun z=>max (J z-E) 0) z
    rw [indicator_of_mem hz]
    exact le_max_left _ _
  have hLac:=R248.Lacunary.lacunary_L1_lower ha hA hc0 hc1
  have hscale:=lacunary_interval_scale Real.pi_pos K c
  simp only [div_self Real.pi_pos.ne',one_mul] at hscale
  have hBase: (2*Real.pi)*((a^3/(Real.sqrt 6*A^2))*Real.sqrt K)≤∫ z in I,|frozenLacunary K c z|:=by
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hLac (by positivity)
  have hOddJ:=paired_odd_integral Real.pi_pos hF hOdd m
  have hLower:(∫ z in I,(1/2:ℝ)*|frozenLacunary K c z|)≤∫ z in I,|F z|:=by
    apply setIntegral_mono_on ((frozenLacunary_continuous K c).abs.continuousOn.integrableOn_compact isCompact_Icc |>.const_mul _)
      (hF.abs.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
    intro z hz
    have hz4:|z|≤4:=abs_le.mpr ⟨by linarith [hz.1,Real.pi_lt_four],by linarith [hz.2,Real.pi_lt_four]⟩
    have hsq:z^2≤16:=by nlinarith [(abs_le.mp hz4).1,(abs_le.mp hz4).2]
    have hP:1/2≤1-z^2/(d:ℝ):=by have hh: z^2/(d:ℝ)≤1/2:=(div_le_iff₀ (by positivity:(0:ℝ)<d)).mpr (by linarith);linarith
    unfold F
    rw [abs_mul,abs_of_nonneg ((show (0:ℝ)≤1/2 by norm_num).trans hP)]
    exact mul_le_mul_of_nonneg_right hP (abs_nonneg _)
  rw [integral_const_mul] at hLower
  have hI: (2*Real.pi)*((a^3/(Real.sqrt 6*A^2))*Real.sqrt K/2-E)≤∫ z in I,f z:=by
    rw [hJL] at hFcmp
    nlinarith [mul_le_mul_of_nonneg_left hBase (by norm_num:(0:ℝ)≤1/2),hLower,hOddJ]
  letI:Fact (0<d):=⟨by omega⟩
  have hComp:∫ u:UnitSphere d,f (Real.sqrt (d:ℝ)*u.1 i) ∂sphereProb d≤∫ u,‖G u-m‖ ∂sphereProb d:=by
    apply integral_mono ((integrable_const M).mono' (hfM.comp (continuous_const.mul (sphere_coord_cont i)).measurable).aestronglyMeasurable
      (Eventually.of_forall (fun u=>hfBound _))) hG
    intro u
    let z:=Real.sqrt (d:ℝ)*u.1 i
    by_cases hz:z∈I
    · have h:=hApprox u (abs_le.mpr hz)
      have hT:=norm_sub_le (G u-m) (G u-(F z:ℂ))
      have he:(G u-m)-(G u-(F z:ℂ))=(F z:ℂ)-m:=by ring
      rw [he] at hT
      change J z≤‖G u-m‖+‖G u-(F z:ℂ)‖ at hT
      change f z≤_
      rw [show f z=max (J z-E) 0 from indicator_of_mem hz _]
      exact max_le (by linarith) (norm_nonneg _)
    · change f z≤_
      rw [show f z=0 from indicator_of_notMem hz _]
      exact norm_nonneg _
  calc
    _=(sphereDensityConst/2)*((2*Real.pi)*((a^3/(Real.sqrt 6*A^2))*Real.sqrt K/2-E)):=by ring
    _≤(sphereDensityConst/2)*(∫ z in I,f z):=mul_le_mul_of_nonneg_left hI (div_nonneg sphereDensityConst_pos.le (by norm_num))
    _≤_:=hInt.trans hComp

lemma ballAnnulus_radial_mass {d:ℕ} (hd:2≤d):
    (1/2:ℝ)≤(d:ℝ)*∫ r in Icc (1-1/(d:ℝ)) 1,r^(d-1) :=by
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have hd0:0<(d:ℝ):=by linarith
  let a:=1-1/(d:ℝ)
  have ha:0≤a:=sub_nonneg.mpr ((div_le_iff₀ hd0).mpr (by linarith))
  have ha1:a≤1:=sub_le_self _ (by positivity)
  have hB:(1:ℝ)+(d:ℝ)*(1/(d:ℝ))≤(1+1/(d:ℝ))^d:=one_add_mul_le_pow (le_trans (by norm_num : (-2:ℝ)≤0) (div_nonneg (by norm_num) hd0.le)) d
  have hA:a*(1+1/(d:ℝ))≤1:=by
    unfold a
    have he:(1-1/(d:ℝ))*(1+1/(d:ℝ))=1-(1/(d:ℝ))^2:=by ring
    rw [he]
    exact sub_le_self _ (sq_nonneg _)
  have hP: a^d*(1+1/(d:ℝ))^d≤1:=by rw [←mul_pow];exact pow_le_one₀ (by positivity) hA
  have h2:2≤(1+1/(d:ℝ))^d:=by
    have he:(d:ℝ)*(1/(d:ℝ))=1:=by field_simp [hd0.ne']
    rw [he] at hB
    linarith
  have hpa:a^d≤1/2:=by nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg ha d)]
  have hcalc:(d:ℝ)*∫ r in Icc a 1,r^(d-1)=1-a^d:=by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ha1,integral_pow]
    rw [show d-1+1=d by omega]
    field_simp [hd0.ne'] <;> simp
  rw [show 1-1/(d:ℝ)=a from rfl,hcalc]
  linarith

end
end R248.Actual
