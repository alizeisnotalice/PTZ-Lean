import Caloric.ActualJWClippedLogEnergy
import Caloric.ActualJWPoissonMaximum
import Caloric.ActualJWInfinitySupport

/-! Actual lower Perron competitor in the genuine infinity chart.
For every y∈K, its harmonic point-minus-equilibrium potential is
bounded above and has limsup at each physical boundary ≤ log distance
+ Robin energy. This argument works at irregular points as well:
global G≥0, not boundary equality, is the only needed Green property.
The continuous clipped data preserve the inequality at the pole. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

theorem jw_infinity_point_harmonic_chart (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0){y:ℂ}(hy:y∈K):
    HarmonicOnNhd (jwInfinityPointPotential μ K y) (jwInfinityChart K):=by
  intro w hw
  by_cases h:w=0
  · subst w
    exact jw_infinity_point_harmonic_zero μ hK hμ y
  · exact jw_infinity_point_harmonic_nonzero μ hK hy h (hw.resolve_left h)

theorem jw_infinity_point_upper_bound (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    {y:ℂ}(hy:y∈K):
    ∃B:ℝ,∀w∈jwInfinityChart K,jwInfinityPointPotential μ K y w≤B:=by
  let H:=jwInfinityPointPotential μ K y
  let γ:ℝ:=(jwLogEnergy μ).toReal
  have hH:=jw_infinity_point_harmonic_zero μ hK hμ y
  have hH0:H 0=0:=by simp [H,jwInfinityPointPotential]
  have hC:ContinuousAt H 0:=hH.1.continuousAt
  have hN:∀ᶠw in 𝓝 (0:ℂ),H w<1:=
    hC.tendsto.eventually (Iio_mem_nhds (by rw [hH0];norm_num))
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp hN
  let B:=max 1 (γ+Real.log (r⁻¹+‖y‖))
  refine ⟨B,?_⟩
  intro w hw
  by_cases hW:w∈ball (0:ℂ) r
  · exact (le_of_lt (hR hW)).trans (le_max_left _ _)
  · have hwR:r≤‖w‖:=by
      have hh:¬‖w‖<r:=by simpa [mem_ball,dist_zero_right] using hW
      exact le_of_not_gt hh
    have hw0:w≠0:=norm_ne_zero_iff.mp ((hr.trans_le hwR).ne')
    have hwK:w⁻¹∉K:=hw.resolve_left hw0
    have hG:=jw_equilibrium_green_nonnegative hK μ hμ hMin hFin w⁻¹ hwK
    have hDist:‖w⁻¹-y‖≤r⁻¹+‖y‖:=by
      calc
        _≤‖w⁻¹‖+‖y‖:=norm_sub_le _ _
        _≤r⁻¹+‖y‖:=by
          rw [norm_inv]
          exact add_le_add (inv_le_inv₀ (hr.trans_le hwR) hr |>.2 hwR) le_rfl
    have hPos:0<‖w⁻¹-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun e=>hwK (e.symm▸hy)))
    have hLog:=Real.log_le_log hPos hDist
    change jwInfinityPointPotential μ K y w≤B
    rw [jwInfinityPointPotential,if_neg hw0]
    apply le_trans _ (le_max_right 1 (γ+Real.log (r⁻¹+‖y‖)))
    unfold γ
    linarith

theorem jw_log_le_clipped_of_le_one {y z:ℂ}{m:ℕ}(hne:z≠y)
    (h:Real.log ‖z-y‖≤1):Real.log ‖z-y‖≤jwClippedLog y m z:=by
  unfold jwClippedLog
  apply le_min h
  rw [dist_eq_norm,norm_sub_rev y z]
  exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (le_max_left _ _)

def jwInfinityClippedDatum (γ:ℝ)(y:ℂ)(m:ℕ):ℂ→ᵇℝ:=
  BoundedContinuousFunction.const ℂ γ+jwClippedLogBCF y m

@[simp] theorem jwInfinityClippedDatum_apply (γ:ℝ)(y z:ℂ)(m:ℕ):
    jwInfinityClippedDatum γ y m z=γ+jwClippedLog y m z:=rfl

theorem jw_infinity_point_boundary_cap (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    {y:ℂ}(hy:y∈K)(hDiam:∀a∈K,dist y a≤1)(m:ℕ)
    {e:ℂ}(he:e∈frontier (jwInfinityChart K)){ε:ℝ}(hε:0<ε):
    ∀ᶠw in 𝓝[jwInfinityChart K] e,
      jwInfinityPointPotential μ K y w≤
        jwInfinityClippedDatum (jwLogEnergy μ).toReal y m e⁻¹+ε:=by
  let D:=jwInfinityChart K
  let γ:ℝ:=(jwLogEnergy μ).toReal
  let f:=jwInfinityClippedDatum γ y m
  have hO:IsOpen D:=jwInfinityChart_open_compact hK
  have heD:e∉D:=by
    have h:=he
    rw [frontier,hO.interior_eq] at h
    exact h.2
  have heNe:e≠0:=fun h=>heD (Or.inl h)
  have heK:e⁻¹∈K:=by
    by_contra h
    exact heD (Or.inr h)
  have hDist:‖e⁻¹-y‖≤1:=by
    have h:=hDiam e⁻¹ heK
    simpa [dist_eq_norm,norm_sub_rev y e⁻¹] using h
  have hInv:ContinuousAt (Inv.inv:ℂ→ℂ) e:=continuousAt_inv₀ heNe
  have hC:ContinuousAt (fun w:ℂ=>‖w⁻¹-y‖) e:=(hInv.sub continuousAt_const).norm
  have hE:1<Real.exp (1:ℝ):= (Real.one_lt_exp_iff).mpr zero_lt_one
  have hSmall:∀ᶠw in 𝓝 e,‖w⁻¹-y‖<Real.exp 1:=hC.tendsto.eventually
    (Iio_mem_nhds (hDist.trans_lt hE))
  have hF:ContinuousAt (fun w:ℂ=>f w⁻¹) e:=f.continuous.continuousAt.comp hInv
  have hFclose:∀ᶠw in 𝓝 e,f w⁻¹<f e⁻¹+ε:=hF.tendsto.eventually
    (Iio_mem_nhds (by linarith))
  have hWne:∀ᶠw in 𝓝 e,w≠0:=isOpen_compl_singleton.mem_nhds heNe
  have hWD:∀ᶠw in 𝓝[D] e,w∈D:=self_mem_nhdsWithin
  filter_upwards [hWD,hWne.filter_mono nhdsWithin_le_nhds,hSmall.filter_mono nhdsWithin_le_nhds,
    hFclose.filter_mono nhdsWithin_le_nhds] with w hwD hwNe hwSmall hwF
  have hwOut:w⁻¹∉K:=hwD.resolve_left hwNe
  have hNe:w⁻¹≠y:=fun h=>hwOut (h.symm▸hy)
  have hLog:Real.log ‖w⁻¹-y‖≤1:=le_of_lt ((Real.log_lt_iff_lt_exp
    (norm_pos_iff.mpr (sub_ne_zero.mpr hNe))).mpr hwSmall)
  have hClip:=jw_log_le_clipped_of_le_one (m:=m) hNe hLog
  have hGreen:=jw_equilibrium_green_nonnegative hK μ hμ hMin hFin w⁻¹ hwOut
  have ht:jwInfinityPointPotential μ K y w≤f w⁻¹:=by
    rw [jwInfinityPointPotential,if_neg hwNe]
    unfold f γ
    rw [jwInfinityClippedDatum_apply]
    linarith
  exact ht.trans (le_of_lt hwF)

end Caloric.Actual
