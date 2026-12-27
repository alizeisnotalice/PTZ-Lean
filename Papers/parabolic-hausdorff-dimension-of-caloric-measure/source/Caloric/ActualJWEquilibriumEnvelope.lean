import Caloric.ActualJWPotentialNearLimit
import Caloric.ActualJWMaximumMean
import Caloric.ActualJWGreenOneForm

/-! Actual signed logarithmic potential outside the true measure
support, compared to the globally finite extended positive kernel.
The upper envelope is assigned the Robin energy exactly on support,
for purposes of the ordinary maximum principle; equality of the
actual potential at every support point is NOT asserted. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jw_restrict_support_eq (μ:Measure ℂ):μ.restrict μ.support=μ:=
  Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae

theorem jw_exterior_signed_le_logPotential (μ:Measure ℂ)[IsFiniteMeasure μ]
    (hS:IsCompact μ.support){z:ℂ}(hz:z∉μ.support):
    -jwExteriorPotential μ μ.support z≤(jwLogPotential μ z).toReal:=by
  let ν:=μ.restrict μ.support
  have hν:ν=μ:=jw_restrict_support_eq μ
  let f:=fun a:ℂ=> -jwExteriorLog z a
  let g:=fun a:ℂ=>max 0 (f a)
  have hfi:Integrable f ν:=(jwExteriorLog_integrableOn μ hS hz).neg
  have hgi:Integrable g ν:=(integrable_const (0:ℝ)).sup hfi
  have hL:ENNReal.ofReal (∫a,g a∂ν)=jwLogPotential μ z:=by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun a=>le_max_left _ _)]
    unfold jwLogPotential
    rw [←hν]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=μ) Measure.isClosed_support.measurableSet] with a ha
    have hNe:z≠a:=fun he=>hz (he.symm ▸ ha)
    simp [g,f,jwLogKernel,hNe,jwExteriorLog,dist_eq_norm]
  have hG:0≤∫a,g a∂ν:=integral_nonneg_of_ae (ae_of_all _ fun a=>le_max_left _ _)
  have hEq:(∫a,g a∂ν)=(jwLogPotential μ z).toReal:=by
    rw [←hL,ENNReal.toReal_ofReal hG]
  unfold jwExteriorPotential
  change -(∫a,jwExteriorLog z a∂ν)≤_
  rw [←integral_neg,←hEq]
  exact integral_mono_ae hfi hgi (ae_of_all _ fun a=>le_max_right _ _)

def jwEquilibriumUpperEnvelope (μ:Measure ℂ)(c:ℝ)(z:ℂ):ℝ:=
  if z∈μ.support then c else -jwExteriorPotential μ μ.support z

theorem jw_exteriorPotential_continuousOn (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K):
    ContinuousOn (jwExteriorPotential μ K) Kᶜ:=by
  intro z hz
  obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK hz
  exact (jwExteriorPotential_hasFDerivAt μ hK hδ hSep).continuousAt.continuousWithinAt

theorem jw_upperEnvelope_continuousOn (μ:Measure ℂ)[IsFiniteMeasure μ]
    (hS:IsCompact μ.support)(c:ℝ):
    ContinuousOn (jwEquilibriumUpperEnvelope μ c) μ.supportᶜ:=by
  apply ((jw_exteriorPotential_continuousOn μ hS).neg).congr
  intro z hz
  have hn:z∉μ.support:=hz
  simp [jwEquilibriumUpperEnvelope,hn]

theorem jw_upperEnvelope_usc (μ:Measure ℂ)[IsFiniteMeasure μ]
    (hS:IsCompact μ.support){c:ℝ≥0∞}(hc:c≠∞)
    (hFin:∀z,jwLogPotential μ z≠∞)
    (hNear:∀x₀∈μ.support,∀ε>0,∃δ>0,∀z∈ball x₀ δ,
      jwLogPotential μ z≤c+ENNReal.ofReal ε):
    UpperSemicontinuous (jwEquilibriumUpperEnvelope μ c.toReal):=by
  intro x t ht
  by_cases hx:x∈μ.support
  · have hlt:c.toReal<t:=by simpa [jwEquilibriumUpperEnvelope,hx] using ht
    let ε:ℝ:=(t-c.toReal)/2
    have hε:0<ε:=half_pos (sub_pos.mpr hlt)
    obtain ⟨δ,hδ,hLocal⟩:=hNear x hx ε hε
    filter_upwards [ball_mem_nhds x hδ] with z hz
    change jwEquilibriumUpperEnvelope μ c.toReal z<t
    by_cases hzS:z∈μ.support
    · simpa [jwEquilibriumUpperEnvelope,hzS] using hlt
    · have hLe:=jw_exterior_signed_le_logPotential μ hS hzS
      have hP: (jwLogPotential μ z).toReal≤c.toReal+ε:=by
        have h:= (ENNReal.toReal_le_toReal (hFin z)
          (ENNReal.add_ne_top.mpr ⟨hc,ENNReal.ofReal_ne_top⟩)).mpr (hLocal z hz)
        simpa only [ENNReal.toReal_add hc ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hε.le] using h
      simp only [jwEquilibriumUpperEnvelope,if_neg hzS]
      unfold ε at hP
      linarith
  · have hOut:IsOpen μ.supportᶜ:=Measure.isOpen_compl_support
    have hCon:= (jw_upperEnvelope_continuousOn μ hS c.toReal x hx).continuousAt
      (hOut.mem_nhds hx)
    exact hCon.upperSemicontinuousAt t ht

theorem jw_upperEnvelope_far_le_zero (μ:Measure ℂ)[IsFiniteMeasure μ]
    (hS:IsCompact μ.support){c R:ℝ}(hR:∀a∈μ.support,‖a‖≤R)
    {z:ℂ}(hz:R+1≤‖z‖):
    jwEquilibriumUpperEnvelope μ c z≤0:=by
  have hzS:z∉μ.support:=fun he=>by linarith [hR z he]
  rw [jwEquilibriumUpperEnvelope,if_neg hzS,neg_nonpos,jwExteriorPotential]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=μ) Measure.isClosed_support.measurableSet] with a ha
  have hD:1≤‖z-a‖:=by
    have ht:=norm_add_le (z-a) a
    rw [sub_add_cancel] at ht
    linarith [hR a ha]
  exact Real.log_nonneg hD

end Caloric.Actual
