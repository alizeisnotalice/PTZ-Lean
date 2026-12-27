import Caloric.ActualJWAnnularControl
import Caloric.ActualJWInfinityFlux

/-! Actual potential difference estimates needed in the non-boundary
level-curve branch of JW §3. The level intersection can be shown by
comparing entire inner and outer circles, rather than extending an
implicit curve until a contradiction. The singularities stay outside
the entire comparison annulus. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory RealInnerProductSpace ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Complex Real

/-- Actual disk log-potential estimate around its center. -/
theorem jwDiscPotential_point_error (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(c z:ℂ){r:ℝ}
    (hr:0≤r)(hRad:∀a∈K,‖a-c‖≤r)(hS:0<‖z-c‖)(hBig:2*r≤‖z-c‖):
    |jwExteriorPotential μ K z-(μ K).toReal*Real.log ‖z-c‖|≤
      (μ K).toReal*(2*r/‖z-c‖):=by
  let ν:=μ.restrict K
  have hzK:z∉K:=by intro hz;linarith [hRad z hz]
  have hI:Integrable (jwExteriorLog z) ν:=jwExteriorLog_integrableOn μ hK hzK
  have hEq:(∫ a,jwExteriorLog z a-Real.log ‖z-c‖∂ν)=
      jwExteriorPotential μ K z-(μ K).toReal*Real.log ‖z-c‖:=by
    rw [integral_sub hI (integrable_const _),integral_const]
    simp [jwExteriorPotential,ν,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  rw [←hEq]
  have hB:∀ᵐa∂ν,‖jwExteriorLog z a-Real.log ‖z-c‖‖≤2*r/‖z-c‖:=by
    filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    have h:=jwLog_scaled_kernel_error (z-c) (a-c) hr (hRad a ha) hS hBig
    have he:jwExteriorLog (z-c) (a-c)=jwExteriorLog z a:=by
      unfold jwExteriorLog
      rw [show (z-c)-(a-c)=z-a by abel]
    rwa [Real.norm_eq_abs,←he]
  refine (by simpa [Measure.real,Real.norm_eq_abs,ν,Measure.restrict_apply_univ] using
    norm_integral_le_of_norm_le_const (μ:=ν) hB : _≤(2*r/‖z-c‖)*(μ K).toReal).trans_eq (mul_comm _ _)

theorem jwFarLog_difference (c z a:ℂ)
    (ha:0<‖c-a‖)(hz:‖z-c‖≤‖c-a‖/2):
    |jwExteriorLog z a-jwExteriorLog c a|≤2*‖z-c‖/‖c-a‖:=by
  have hne:c-a≠0:=norm_pos_iff.mp ha
  let w:ℂ:=(c-z)/(c-a)
  have hw:‖w‖≤1/2:=by
    change ‖(c-z)/(c-a)‖≤_
    rw [norm_div,norm_sub_rev c z]
    exact (div_le_iff₀ ha).2 (by linarith)
  have hW:1-w≠0:=by
    intro h
    have he:w=1:=(sub_eq_zero.mp h).symm
    rw [he,norm_one] at hw
    norm_num at hw
  have hFact:z-a=(c-a)*(1-w):=by
    unfold w
    field_simp [hne]
    <;> ring
  unfold jwExteriorLog
  rw [hFact,norm_mul,
    Real.log_mul ha.ne' (norm_ne_zero_iff.mpr hW),add_sub_cancel_left]
  refine (jw_log_one_sub_small w hw).trans_eq ?_
  simp [w,norm_div,norm_sub_rev,div_eq_mul_inv,mul_assoc]

theorem jwFarPotential_difference_bound (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(c z:ℂ){r M:ℝ}(hr:0<r)(hM:0≤M)
    (N:ℕ)(hNear:‖z-c‖≤r/2)
    (hFar:∀a∈K,r≤dist a c ∧ dist a c<(2:ℝ)^N*r)
    (hGrowth:∀j<N,(μ.restrict K).real (ball c ((2:ℝ)^(j+1)*r))≤M*((2:ℝ)^(j+1)*r)):
    |jwExteriorPotential μ K z-jwExteriorPotential μ K c|≤(4*M*N)*‖z-c‖:=by
  let ν:=μ.restrict K
  have hc: c∉K:=by intro hc;have h:=(hFar c hc).1;simp at h;exact (not_le_of_gt hr) h
  have hz: z∉K:=by
    intro hz
    have h:=(hFar z hz).1
    rw [dist_eq_norm] at h
    linarith
  have hI:Integrable (jwExteriorLog z) ν:=jwExteriorLog_integrableOn μ hK hz
  have hJ:Integrable (jwExteriorLog c) ν:=jwExteriorLog_integrableOn μ hK hc
  have hEq:(∫ a,jwExteriorLog z a-jwExteriorLog c a∂ν)=
      jwExteriorPotential μ K z-jwExteriorPotential μ K c:=
    integral_sub hI hJ
  have hS:∀ᵐa∂ν,r≤dist a c ∧ dist a c<(2:ℝ)^N*r:=by
    filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    exact hFar a ha
  have hRecip:Integrable (fun a=>1/dist a c) ν:=by
    have hm:Measurable (fun a:ℂ=>1/dist a c):=measurable_const.div
      ((continuous_id.dist continuous_const).measurable)
    apply Integrable.of_bound hm.aestronglyMeasurable (1/r)
    filter_upwards [hS] with a ha
    rw [Real.norm_of_nonneg (by positivity : 0≤1/dist a c)]
    exact one_div_le_one_div_of_le hr ha.1
  have hPoint:∀ᵐa∂ν,‖jwExteriorLog z a-jwExteriorLog c a‖≤
      (2*‖z-c‖)*(1/dist a c):=by
    filter_upwards [hS] with a ha
    have ha':r≤‖c-a‖:=by simpa only [dist_eq_norm,norm_sub_rev] using ha.1
    have h:=jwFarLog_difference c z a (hr.trans_le ha') (by linarith)
    rw [Real.norm_eq_abs,dist_eq_norm,norm_sub_rev a c]
    convert h using 1 <;> ring
  rw [←hEq,←Real.norm_eq_abs]
  calc
    _≤∫ a,‖jwExteriorLog z a-jwExteriorLog c a‖∂ν:=norm_integral_le_integral_norm _
    _≤∫ a,(2*‖z-c‖)*(1/dist a c)∂ν:=
      integral_mono_ae (hI.sub hJ).norm (hRecip.const_mul _) hPoint
    _=(2*‖z-c‖)*∫ a,1/dist a c∂ν:=integral_const_mul _ _
    _≤(2*‖z-c‖)*(2*M*N):=mul_le_mul_of_nonneg_left
      (jw_reciprocal_shell_bound ν c hr hM N hS hGrowth) (by positivity)
    _=_:=by ring

/-- Quantitative level bracket from the true inner log mass m and
the far potential perturbation B. Distinct from the boundary case
where the actual disk itself is the chosen level curve. -/
theorem jw_level_annulus_bracket {m α L r B γ V₀:ℝ}
    (hm:0<m)(hα:0<α)(hr:0≤r)(hrα:2*r≤α)(hL:α<L)
    (hlog:4≤Real.log L-Real.log α)(hB:0≤B)(hBL:B*L≤m/4)
    (u v:ℂ→ℝ)(c:ℂ)
    (hu:∀z,α≤‖z-c‖→‖z-c‖≤L→
      |u z-m*Real.log ‖z-c‖|≤m*(2*r/‖z-c‖))
    (hv:∀z,‖z-c‖≤L→|v z-V₀|≤B*‖z-c‖):
    let h:=m*(Real.log α+2)+V₀+γ
    (∀z,‖z-c‖=α→u z+v z+γ<h) ∧
    (∀z,‖z-c‖=L→h<u z+v z+γ):=by
  intro h
  have hL0:0<L:=hα.trans hL
  have hBL':B*α≤m/4:=(mul_le_mul_of_nonneg_left hL.le hB).trans hBL
  have hrL:2*r≤L:=hrα.trans hL.le
  have hUα:2*r/α≤1:=(div_le_one hα).2 hrα
  have hUL:2*r/L≤1:=(div_le_one hL0).2 hrL
  constructor
  · intro z hz
    have h1:=hu z (by rw [hz]) (by rw [hz];exact hL.le)
    have h2:=hv z (by rw [hz];exact hL.le)
    rw [hz] at h1 h2
    have h1':u z-m*Real.log α≤m:=((abs_le.mp h1).2).trans
      (by simpa using mul_le_mul_of_nonneg_left hUα hm.le)
    have h2':v z-V₀≤m/4:=((abs_le.mp h2).2).trans hBL'
    change u z+v z+γ<m*(Real.log α+2)+V₀+γ
    nlinarith
  · intro z hz
    have h1:=hu z (by rw [hz];exact hL.le) (by rw [hz])
    have h2:=hv z (by rw [hz])
    rw [hz] at h1 h2
    have h1':-m≤u z-m*Real.log L:=by
      have hh:= (abs_le.mp h1).1
      have hBound:m*(2*r/L)≤m:=by simpa using mul_le_mul_of_nonneg_left hUL hm.le
      linarith
    have h2':-(m/4)≤v z-V₀:=by linarith [(abs_le.mp h2).1,hBL]
    have h3:=mul_le_mul_of_nonneg_left hlog hm.le
    change m*(Real.log α+2)+V₀+γ<u z+v z+γ
    nlinarith

end Caloric.Actual
