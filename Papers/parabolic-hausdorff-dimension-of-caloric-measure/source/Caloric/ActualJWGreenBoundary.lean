import Caloric.ActualJWEquilibriumDomination

/-! Actual vanishing boundary limits of the equilibrium Green-candidate
at every point of equilibrium potential equality. We never infer
continuity at the exceptional set; every compact subset of the
strict deficient-potential locus has exactly zero normalized capacity.
The small positive-log correction is explicitly bounded by the
distance to the boundary point for a diameter-one compact. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jw_exterior_logPotential_split (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0){z:ℂ}(hz:z∉K):
    (jwLogPotential μ z).toReal =
      -jwExteriorPotential μ K z+∫a in K,max 0 (jwExteriorLog z a)∂μ:=by
  let ν:=μ.restrict K
  let f:=fun a:ℂ=>jwExteriorLog z a
  let g:=fun a:ℂ=>max 0 (-f a)
  let h:=fun a:ℂ=>max 0 (f a)
  have hν:ν=μ:=Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  have hfi:Integrable f ν:=jwExteriorLog_integrableOn μ hK hz
  have hgi:Integrable g ν:=(integrable_const (0:ℝ)).sup hfi.neg
  have hhi:Integrable h ν:=(integrable_const (0:ℝ)).sup hfi
  have hL:ENNReal.ofReal (∫a,g a∂ν)=jwLogPotential μ z:=by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun a=>le_max_left _ _)]
    unfold jwLogPotential
    rw [←hν]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
    have hNe:z≠a:=fun he=>hz (he.symm ▸ ha)
    simp [g,f,jwLogKernel,hNe,jwExteriorLog,dist_eq_norm]
  have hG:0≤∫a,g a∂ν:=integral_nonneg_of_ae (ae_of_all _ fun a=>le_max_left _ _)
  rw [←hL,ENNReal.toReal_ofReal hG]
  change (∫a,g a∂ν)=-(∫a,f a∂ν)+(∫a,h a∂ν)
  rw [←integral_neg]
  have hNeg:Integrable (fun a=> -f a) ν:=hfi.neg
  rw [←integral_add hNeg hhi]
  apply integral_congr_ae
  exact ae_of_all _ fun a=>by
    change max 0 (-f a)= -f a+max 0 (f a)
    by_cases ht:0≤f a
    · rw [max_eq_left (neg_nonpos.mpr ht),max_eq_right ht];ring
    · have hn: f a≤0:=le_of_not_ge ht
      rw [max_eq_right (neg_nonneg.mpr hn),max_eq_left hn];ring

theorem jw_positiveLog_correction_near (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    {z x:ℂ}(hz:z∉K)(hDiam:∀a∈K,‖x-a‖≤1):
    (∫a in K,max 0 (jwExteriorLog z a)∂μ)≤‖z-x‖:=by
  let ν:=μ.restrict K
  have hν:ν=μ:=Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  have hI:Integrable (fun a=>max 0 (jwExteriorLog z a)) ν:=
    (integrable_const _).sup (jwExteriorLog_integrableOn μ hK hz)
  calc
    _≤∫a,‖z-x‖∂ν:=by
      apply integral_mono_ae hI (integrable_const _)
      filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
      have hpos:0<‖z-a‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun he=>hz (he.symm ▸ ha)))
      have hR:‖z-a‖≤1+‖z-x‖:=by
        have ht:=norm_add_le (z-x) (x-a)
        rw [sub_add_sub_cancel] at ht
        linarith [hDiam a ha]
      unfold jwExteriorLog
      apply max_le (norm_nonneg _)
      exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    _=_:=by rw [hν,integral_const];simp

theorem jw_equilibrium_green_boundary_limit {K:Set ℂ}(hK:IsCompact K)
    (μ:Measure ℂ)[IsProbabilityMeasure μ](hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    {x:ℂ}(hEq:jwLogPotential μ x=jwLogEnergy μ)
    (hDiam:∀a∈K,‖x-a‖≤1):
    Tendsto (fun z=>jwExteriorPotential μ K z+(jwLogEnergy μ).toReal)
      (𝓝[Kᶜ] x) (𝓝 0):=by
  let c:=jwLogEnergy μ
  have hNonneg:=jw_equilibrium_green_nonnegative hK μ hμ hMin hFin
  obtain ⟨hF,_⟩:=jw_equilibrium_boundary_cap hK μ hμ hMin hFin
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t:=c.toReal-ε/2
  have hL:∀ᶠz in 𝓝 x,t≤(jwLogPotential μ z).toReal:=by
    by_cases ht:t≤0
    · exact Eventually.of_forall fun z=>ht.trans ENNReal.toReal_nonneg
    · have htpos:0<t:=lt_of_not_ge ht
      have htL:t<c.toReal:=by unfold t;linarith
      have hOrd:ENNReal.ofReal t<c:=by
        calc
          _<ENNReal.ofReal c.toReal:=(ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 htL
          _=c:=ENNReal.ofReal_toReal hFin
      have hNear:(jwLogPotential μ) ⁻¹' Ioi (ENNReal.ofReal t)∈𝓝 x:=
        ((jwLogPotential_lowerSemicontinuous μ).isOpen_preimage _).mem_nhds
          (by simp only [mem_preimage,mem_Ioi,hEq];exact hOrd)
      filter_upwards [hNear] with z hz
      have hm:= (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (hF z)).mpr
        (le_of_lt hz)
      simpa only [ENNReal.toReal_ofReal htpos.le] using hm
  have hKae:∀ᶠz in 𝓝[Kᶜ] x,z∈Kᶜ:=self_mem_nhdsWithin
  have hBall:∀ᶠz in 𝓝 x,z∈ball x (ε/2):=ball_mem_nhds x (half_pos hε)
  filter_upwards [hKae,hL.filter_mono nhdsWithin_le_nhds,
    hBall.filter_mono nhdsWithin_le_nhds] with z hz hzL hzB
  have hN:=hNonneg z hz
  have hB:‖z-x‖<ε/2:=by simpa [dist_eq_norm] using mem_ball.mp hzB
  have hSplit:=jw_exterior_logPotential_split μ hK hμ hz
  have hCorr:=jw_positiveLog_correction_near μ hK hμ hz hDiam
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hN]
  change t≤(jwLogPotential μ z).toReal at hzL
  unfold t c at hzL
  linarith

theorem jw_equilibrium_deficientCarrier_compact_capacity_zero
    {K A:Set ℂ}(μ:Measure ℂ)[IsProbabilityMeasure μ](hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    (hA:IsCompact A)(hAn:A.Nonempty)
    (hSub:A⊆{x∈K|jwLogPotential μ x<jwLogEnergy μ}):
    jwLogCapacity A=0:=
  jw_equilibrium_compact_sublevel_capacity_zero μ hμ hMin hFin hA hAn
    (fun z hz=>(hSub hz).1) (fun z hz=>(hSub hz).2)

/-- Equilibrium potential is bounded by its energy on *all* of the
diameter-one compact carrier, not just the support of the equilibrium
measure. The signed comparison and the zero positive-log correction
are both genuine proved ingredients. -/
theorem jw_equilibrium_potential_cap_carrier {K:Set ℂ}(hK:IsCompact K)
    (μ:Measure ℂ)[IsProbabilityMeasure μ](hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈K,∀a∈K,‖x-a‖≤1):
    ∀x∈K,jwLogPotential μ x≤jwLogEnergy μ:=by
  obtain ⟨hC,hN⟩:=jw_support_compact_nonempty μ hK hμ
  obtain ⟨hF,hNear⟩:=jw_equilibrium_boundary_cap hK μ hμ hMin hFin
  have hS:=jw_upperEnvelope_global_cap μ hC hFin hF hNear
  have hCap:∀x∈μ.support,jwLogPotential μ x≤jwLogEnergy μ:=
    (jw_equilibrium_support_cap_and_atomless μ hμ hMin hFin).1
  have hSub:μ.support⊆K:=Measure.support_subset_of_isClosed hK.isClosed (ae_iff.mpr hμ)
  intro x hx
  by_cases hxS:x∈μ.support
  · exact hCap x hxS
  · have hEnv:=hS x
    simp only [jwEquilibriumUpperEnvelope,if_neg hxS] at hEnv
    have hSplit:=jw_exterior_logPotential_split μ hC Measure.measure_compl_support hxS
    have hZero:=jw_positiveLog_correction_near μ hC Measure.measure_compl_support
      (z:=x) (x:=x) hxS (fun a ha=>hDiam x hx a (hSub ha))
    rw [sub_self,norm_zero] at hZero
    apply (ENNReal.toReal_le_toReal (hF x) hFin).mp
    linarith

theorem jw_equilibrium_nonEquality_compact_capacity_zero {K A:Set ℂ}
    (hK:IsCompact K)(μ:Measure ℂ)[IsProbabilityMeasure μ](hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈K,∀a∈K,‖x-a‖≤1)
    (hA:IsCompact A)(hAn:A.Nonempty)
    (hSub:A⊆{x∈K|jwLogPotential μ x≠jwLogEnergy μ}):
    jwLogCapacity A=0:=by
  apply jw_equilibrium_compact_sublevel_capacity_zero μ hμ hMin hFin hA hAn
    (fun z hz=>(hSub hz).1)
  intro z hz
  exact lt_of_le_of_ne
    (jw_equilibrium_potential_cap_carrier hK μ hμ hMin hFin hDiam z (hSub hz).1)
    (hSub hz).2

end Caloric.Actual
