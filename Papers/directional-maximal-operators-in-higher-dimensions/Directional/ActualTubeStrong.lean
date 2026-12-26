import Directional.ActualTubeComparison
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000

def tubeStrongC (d:ℕ)(p C:ℝ):ℝ:=(2*(8:ℝ)^d)*C*((ballStrongC d 0 p).toReal)^(p⁻¹)

lemma ballStrongC_finite (d:ℕ)(p:ℝ):ballStrongC d 0 p≠⊤:=ENNReal.ofReal_ne_top

lemma tubeStrongC_power {d:ℕ}{p C:ℝ}(hp:0<p)(hC:0≤C):
    ENNReal.ofReal ((tubeStrongC d p C)^p)=
      (tubeComparisonC d)^p * ENNReal.ofReal (C^p)*ballStrongC d 0 p:=by
  unfold tubeStrongC tubeComparisonC
  rw [Real.mul_rpow (mul_nonneg (by positivity) hC) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    Real.mul_rpow (by positivity) hC,
    Real.rpow_inv_rpow ENNReal.toReal_nonneg hp.ne',
    ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hC _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
    ENNReal.ofReal_toReal (ballStrongC_finite d p),
    ←ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]

/-- The actual strong line bound gives the actual uncentered circular
tube bound for each p>1, on all AE measurable inputs. -/
theorem actual_strong_tube_of_line {d:ℕ}[Nonempty (Fin d)] (S:Set (EVec d))
    {p C:ℝ}(hp:1<p)(hC:0≤C)(hs:StrongEnergy (lineMax S) volume p C):
    StrongEnergy (tubeMax volume S) volume p (tubeStrongC d p C):=by
  intro f hf hfE
  let g:=R136.posMax 0 f
  have hg:Measurable g:=R136.posMax_measurable (by norm_num) f
  have hgE:(∫⁻ x,g x^p)≤ballStrongC d 0 p*(∫⁻ x,f x^p):=actual_ball_strong_ae f hf hp
  have hgfin:(∫⁻ x,g x^p)≠⊤:=
    (hgE.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ballStrongC_finite d p)) (lt_top_iff_ne_top.mpr hfE))).ne
  obtain ⟨hM,hME⟩:=hs g hg.aemeasurable hgfin
  refine ⟨(actual_tubeMax_measurable volume S f).aemeasurable,?_⟩
  have hp0:0<p:=by linarith
  have hT:=actual_line_to_tube S f hf
  have hpow:∀ x,(tubeMax volume S f x)^p ≤ (tubeComparisonC d)^p * (lineMax S g x)^p:=by
    intro x
    rw [←ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact ENNReal.rpow_le_rpow (hT x) hp0.le
  rw [tubeStrongC_power hp0 hC]
  calc
    _≤∫⁻ x,(tubeComparisonC d)^p * (lineMax S g x)^p:=lintegral_mono hpow
    _=(tubeComparisonC d)^p * (∫⁻ x,(lineMax S g x)^p):=
      lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hM)
    _≤(tubeComparisonC d)^p*(ENNReal.ofReal (C^p)*(∫⁻ x,g x^p)):=
      mul_le_mul_left' hME _
    _≤(tubeComparisonC d)^p*(ENNReal.ofReal (C^p)*(ballStrongC d 0 p*(∫⁻ x,f x^p))):=
      mul_le_mul_left' (mul_le_mul_left' hgE _) _
    _=_:=by ac_rfl
end
end Directional
