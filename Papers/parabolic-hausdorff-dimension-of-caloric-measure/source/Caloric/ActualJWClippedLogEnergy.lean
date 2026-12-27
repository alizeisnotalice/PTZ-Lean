import Caloric.ActualJWGreenBoundary
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! Exact continuous clipped logarithms and the all-level energy
receiver. On a diameter-one carrier the negative clipped log equals
the actual increasing extended-log truncation (including the diagonal).
A lower bound on every bounded continuous signed log integral
therefore proves finite true equilibrium energy, not a moment proxy. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Metric Real Complex

def jwClippedLog (y:ℂ)(m:ℕ)(z:ℂ):ℝ:=
  min 1 (Real.log (max (dist y z) (Real.exp (-(m:ℝ)))))

theorem jw_clippedLog_bounds (y:ℂ)(m:ℕ)(z:ℂ):
    -(m:ℝ)≤jwClippedLog y m z ∧ jwClippedLog y m z≤1:=by
  unfold jwClippedLog
  refine ⟨le_min (by have h:0≤(m:ℝ):=Nat.cast_nonneg m;linarith) ?_,min_le_left _ _⟩
  calc
    -(m:ℝ)=Real.log (Real.exp (-(m:ℝ))):=(Real.log_exp _).symm
    _≤_:=Real.log_le_log (Real.exp_pos _) (le_max_right _ _)

theorem jw_clippedLog_continuous (y:ℂ)(m:ℕ):Continuous (jwClippedLog y m):=by
  unfold jwClippedLog
  exact continuous_const.min
    (((continuous_const.dist continuous_id).max continuous_const).log
      (fun z=>ne_of_gt ((Real.exp_pos _).trans_le (le_max_right _ _))))

def jwClippedLogBCF (y:ℂ)(m:ℕ):ℂ→ᵇℝ:=
  BoundedContinuousFunction.mkOfBound ⟨jwClippedLog y m,jw_clippedLog_continuous y m⟩
    ((m:ℝ)+1) (fun a b=>by
      have ha:=jw_clippedLog_bounds y m a
      have hb:=jw_clippedLog_bounds y m b
      rw [Real.dist_eq]
      change |jwClippedLog y m a-jwClippedLog y m b|≤(m:ℝ)+1
      exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩)

@[simp] theorem jw_clippedLogBCF_apply (y:ℂ)(m:ℕ)(z:ℂ):
    jwClippedLogBCF y m z=jwClippedLog y m z:=rfl

theorem jw_clippedLog_le_zero {y z:ℂ}(h:dist y z≤1)(m:ℕ):
    jwClippedLog y m z≤0:=by
  unfold jwClippedLog
  apply (min_le_right _ _).trans
  have hE:Real.exp (-(m:ℝ))≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))
  exact Real.log_nonpos (le_trans (Real.exp_pos _).le (le_max_right _ _)) (max_le h hE)

theorem jw_clippedLog_eq_truncated {y z:ℂ}(h:dist y z≤1)(m:ℕ):
    ENNReal.ofReal (-jwClippedLog y m z)=(jwLogTruncated m (y,z):ℝ≥0∞):=by
  have hE:Real.exp (-(m:ℝ))≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))
  have hL:Real.log (max (dist y z) (Real.exp (-(m:ℝ))))≤0:=
    Real.log_nonpos ((Real.exp_pos _).le.trans (le_max_right _ _)) (max_le h hE)
  unfold jwClippedLog jwLogTruncated
  rw [min_eq_right (hL.trans zero_le_one),ENNReal.ofNNReal_toNNReal]

theorem jw_logPotential_of_clipped_lower (ω:Measure ℂ)[IsProbabilityMeasure ω]
    {K:Set ℂ}(hω:ω Kᶜ=0){y:ℂ}(hDiam:∀a∈K,dist y a≤1)
    {γ:ℝ}(hγ:0≤γ)
    (hBound:∀m:ℕ,-γ≤∫a,jwClippedLogBCF y m a∂ω):
    jwLogPotential ω y≤ENNReal.ofReal γ:=by
  have hA:∀ᵐ a∂ω,a∈K:=ae_iff.mpr hω
  unfold jwLogPotential
  have hE:(fun a:ℂ=>jwLogKernel y a)=(fun a:ℂ=>⨆m:ℕ,(jwLogTruncated m (y,a):ℝ≥0∞)):=by
    funext a
    exact jwLogKernel_eq_iSup_truncated (y,a)
  have hMeas:∀m:ℕ,Measurable (fun a:ℂ=>(jwLogTruncated m (y,a):ℝ≥0∞)):=fun m=>
    (jwLogTruncated_continuous (X:=ℂ) m).measurable.coe_nnreal_ennreal.comp
      (measurable_const.prodMk measurable_id)
  rw [hE,lintegral_iSup hMeas]
  · apply iSup_le
    intro m
    let f:=jwClippedLogBCF y m
    have hi:Integrable (fun a=> -(f a)) ω:=(f.integrable (μ:=ω)).neg
    have hnn:0≤ᵐ[ω](fun a=> -(f a)):=hA.mono fun a ha=>
      neg_nonneg.mpr (jw_clippedLog_le_zero (hDiam a ha) m)
    calc
      _=∫⁻a,ENNReal.ofReal (-f a)∂ω:=lintegral_congr_ae
        (hA.mono fun a ha=>(jw_clippedLog_eq_truncated (hDiam a ha) m).symm)
      _=ENNReal.ofReal (∫a, -f a∂ω):=(ofReal_integral_eq_lintegral_ofReal hi hnn).symm
      _≤ENNReal.ofReal γ:=by
        rw [integral_neg]
        exact ENNReal.ofReal_le_ofReal (neg_le.mpr (hBound m))
  · intro m n h a
    exact ENNReal.coe_le_coe.mpr (jwLogTruncated_mono h (y,a))

/-- Exact equilibrium conclusion for a physical probability once all
clipped log tests are proved. No uniqueness of equilibrium is needed. -/
theorem jw_energy_minimizer_of_clipped_lower (ω:Measure ℂ)[IsProbabilityMeasure ω]
    {K:Set ℂ}(hω:ω Kᶜ=0)(hDiam:∀y∈K,∀a∈K,dist y a≤1)
    (hMin:jwLogMinEnergy K≠∞)
    (hBound:∀y∈K,∀m:ℕ,-(jwLogMinEnergy K).toReal≤
      ∫a,jwClippedLogBCF y m a∂ω):
    jwLogEnergy ω=jwLogMinEnergy K:=by
  have hLow:jwLogMinEnergy K≤jwLogEnergy ω:=
    sInf_le ⟨ω,inferInstance,hω,rfl⟩
  apply le_antisymm _ hLow
  unfold jwLogEnergy
  calc
    _≤∫⁻y,jwLogMinEnergy K∂ω:=by
      apply lintegral_mono_ae
      have hA:∀ᵐy∂ω,y∈K:=ae_iff.mpr hω
      filter_upwards [hA] with y hy
      have h:=jw_logPotential_of_clipped_lower ω hω (hDiam y hy) ENNReal.toReal_nonneg (hBound y hy)
      rwa [ENNReal.ofReal_toReal hMin] at h
    _=_:=by simp

end Caloric.Actual
