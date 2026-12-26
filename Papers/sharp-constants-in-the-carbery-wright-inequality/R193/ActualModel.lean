import R193.ModelLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
namespace R193
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

def exponentialMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun z=>ENNReal.ofReal (Real.exp (-z)))

lemma exp_integrable_Ioi : IntegrableOn (fun z:ℝ=>Real.exp (-z)) (Ioi 0) volume:=by
  simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (a:=(-1:ℝ)) (by norm_num) (0:ℝ)
lemma exp_measure_univ:exponentialMeasure univ=1:=by
  unfold exponentialMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal exp_integrable_Ioi (Eventually.of_forall fun z=>(Real.exp_pos _).le)]
  have H:=expMoment_eq_integral (h:=0) (by norm_num)
  simp [expMoment,expPdf] at H
  rw [H,ENNReal.ofReal_one]

instance exponentialMeasure_prob : IsProbabilityMeasure exponentialMeasure:=⟨exp_measure_univ⟩

lemma exponentialMeasure_positive : ∀ᵐ z ∂exponentialMeasure,0<z:=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma integral_exponentialMeasure (f:ℝ→ℝ):
    ∫ z,f z ∂exponentialMeasure=∫ z in Ioi 0,f z*Real.exp (-z):=by
  unfold exponentialMeasure
  have hM:Measurable (fun z:ℝ=>ENNReal.ofReal (Real.exp (-z))):=(Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hM.aemeasurable
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  exact Eventually.of_forall fun z=>by simp [ENNReal.toReal_ofReal (Real.exp_pos _).le,mul_comm]

lemma exponentialMeasure_tail {a:ℝ} (ha:0≤a):exponentialMeasure (Ioi a)=ENNReal.ofReal (Real.exp (-a)):=by
  unfold exponentialMeasure
  rw [withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi ha),←ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    simpa [neg_one_mul] using (integral_exp_mul_Ioi (a:=(-1:ℝ)) (by norm_num) a)
  · exact exp_integrable_Ioi.mono_set (Ioi_subset_Ioi ha)
  · exact Eventually.of_forall fun z=>(Real.exp_pos _).le

lemma exponentialMeasure_hasNoAtoms : NoAtoms exponentialMeasure:=by
  constructor
  intro x
  unfold exponentialMeasure
  rw [withDensity_apply _ (measurableSet_singleton x)]
  apply setLIntegral_measure_zero
  exact le_antisymm ((Measure.restrict_le_self (s:=Ioi (0:ℝ)) (μ:=volume)) {x} |>.trans (by simp)) (zero_le _)

def modelClock (θ z:ℝ):ℝ:=if θ=0 then z else (1-Real.exp (-θ*z))/θ
def modelMeasure (θ:ℝ):Measure ℝ:=Measure.map (modelClock θ) exponentialMeasure
def modelMoment (θ h:ℝ):ℝ:=∫ z,(modelClock θ z)^h ∂exponentialMeasure

lemma modelClock_zero (θ:ℝ):modelClock θ 0=0:=by simp [modelClock]
lemma modelClock_continuous (θ:ℝ):Continuous (modelClock θ):=by
  unfold modelClock
  split_ifs <;> fun_prop
lemma modelClock_nonneg {θ z:ℝ} (hθ:0≤θ) (hz:0≤z):0≤modelClock θ z:=by
  unfold modelClock
  split_ifs with h0
  · exact hz
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hθ
lemma modelClock_pos {θ z:ℝ} (hθ:0≤θ) (hz:0<z):0<modelClock θ z:=by
  unfold modelClock
  split_ifs with h0
  · exact hz
  · have ht:0<θ:=lt_of_le_of_ne hθ (Ne.symm h0)
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) ht
lemma modelClock_le_self {θ z:ℝ} (hθ:0≤θ) (hz:0≤z):modelClock θ z≤z:=by
  unfold modelClock
  split_ifs with h0
  · exact le_rfl
  · have ht:0<θ:=lt_of_le_of_ne hθ (Ne.symm h0)
    exact (div_le_iff₀ ht).mpr (by linarith [Real.add_one_le_exp (-θ*z)])
lemma modelClock_hasDerivAt (θ z:ℝ):HasDerivAt (modelClock θ) (Real.exp (-θ*z)) z:=by
  unfold modelClock
  by_cases hθ:θ=0
  · simpa [hθ] using hasDerivAt_id z
  · simp only [if_neg hθ]
    have hD:=((hasDerivAt_id z).const_mul (-θ)).exp
    have H:HasDerivAt (fun z:ℝ=>(1-Real.exp (-θ*z))/θ) ((0-Real.exp (-θ*z)*(-θ))/θ) z:=
      (by simpa only [id_eq,mul_one] using (((hasDerivAt_const z (1:ℝ)).sub hD).div_const θ))
    convert H using 1
    field_simp [hθ]
lemma modelClock_strictMono (θ:ℝ):StrictMono (modelClock θ):=by
  apply strictMono_of_deriv_pos
  intro z
  rw [(modelClock_hasDerivAt θ z).deriv]
  exact Real.exp_pos _
lemma modelClock_add (θ a z:ℝ):modelClock θ (a+z)=modelClock θ a+(1-θ*modelClock θ a)*modelClock θ z:=by
  unfold modelClock
  by_cases hθ:θ=0
  · simp [hθ]
  · simp only [if_neg hθ]
    rw [show -θ*(a+z)=(-θ*a)+(-θ*z) by ring,Real.exp_add]
    field_simp [hθ]
    ring
lemma modelClock_gap (θ a:ℝ):1-θ*modelClock θ a=Real.exp (-θ*a):=by
  unfold modelClock
  by_cases hθ:θ=0
  · simp [hθ]
  · simp only [if_neg hθ]
    field_simp [hθ]
lemma modelClock_lt_inv {θ:ℝ} (hθ:0<θ) (z:ℝ):modelClock θ z<1/θ:=by
  rw [modelClock,if_neg hθ.ne',(div_lt_div_iff_of_pos_right hθ)]
  linarith [Real.exp_pos (-θ*z)]

instance modelMeasure_prob (θ:ℝ):IsProbabilityMeasure (modelMeasure θ):=by
  unfold modelMeasure
  exact isProbabilityMeasure_map (modelClock_continuous θ).measurable.aemeasurable
lemma modelMeasure_tail_clock {θ a:ℝ} (ha:0≤a):
    modelMeasure θ (Ioi (modelClock θ a))=ENNReal.ofReal (Real.exp (-a)):=by
  rw [modelMeasure,Measure.map_apply (modelClock_continuous θ).measurable measurableSet_Ioi]
  have he:modelClock θ ⁻¹' Ioi (modelClock θ a)=Ioi a:=by
    ext z;exact (modelClock_strictMono θ).lt_iff_lt
  rw [he,exponentialMeasure_tail ha]

lemma exp_moment_integrable {r:ℝ} (hr:0≤r):
    Integrable (fun z:ℝ=>z^r) exponentialMeasure:=by
  unfold exponentialMeasure
  apply (integrable_withDensity_iff_integrable_smul' ((Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal)
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mpr
  have hI:IntegrableOn (fun z:ℝ=>Real.exp (-z)*z^r) (Ioi 0) volume:=by
    have h:=integrableOn_rpow_mul_exp_neg_rpow (p:=(1:ℝ)) (s:=r) (by linarith) le_rfl
    simpa [Real.rpow_one,mul_comm] using h
  exact hI.congr (Eventually.of_forall fun z=>by simp [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul])

lemma model_moment_integrable {θ r:ℝ} (hθ:0≤θ) (hr:0≤r):
    Integrable (fun z:ℝ=>(modelClock θ z)^r) exponentialMeasure:=by
  apply (exp_moment_integrable hr).mono'
  · exact ((modelClock_continuous θ).measurable.pow_const _).aestronglyMeasurable
  · filter_upwards [exponentialMeasure_positive] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (modelClock_nonneg hθ hz.le) _)]
    exact Real.rpow_le_rpow (modelClock_nonneg hθ hz.le) (modelClock_le_self hθ hz.le) hr

end
end R193
