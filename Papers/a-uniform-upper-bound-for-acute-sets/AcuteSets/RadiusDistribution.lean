import AcuteSets.RadiusLaw
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter Real
open scoped ENNReal Topology

def stopLoss (μ : Measure ℝ) (v : ℝ) := ∫ r,max (r-v) 0 ∂μ

def tailProb (μ : Measure ℝ) (v : ℝ) := μ.real (Ici v)

def radiusEpsilon (j : ℕ) : ℝ := 1/(j+1 : ℝ)

theorem radiusEpsilon_pos (j : ℕ) : 0<radiusEpsilon j := by unfold radiusEpsilon; positivity

theorem radiusEpsilon_anti : Antitone radiusEpsilon := by
  intro i j hij
  unfold radiusEpsilon
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

theorem radiusEpsilon_limit : Tendsto radiusEpsilon atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Actual probability continuity from below at the strictly positive
radius, not assumed pointwise regularity of its distribution. -/
theorem positive_tail_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ r ∂μ,0<r) : Tendsto (fun j=>tailProb μ (radiusEpsilon j)) atTop (𝓝 1) := by
  have hm : Monotone (fun j=>Ici (radiusEpsilon j)) := fun _ _ h=>Ici_subset_Ici.mpr (radiusEpsilon_anti h)
  have hu : (⋃ j,Ici (radiusEpsilon j))=Ioi (0:ℝ) := by
    ext x;constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact (radiusEpsilon_pos j).trans_le hj
    · intro hx
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0<x from hx)
      exact mem_iUnion.mpr ⟨j,hj.le⟩
  have hae : Ioi (0:ℝ)=ᵐ[μ] univ := by filter_upwards [hpos] with r hr;exact propext (iff_true_intro hr)
  have h := tendsto_measure_iUnion_atTop (μ:=μ) hm
  rw [hu,measure_congr hae,measure_univ] at h
  have h' := (ENNReal.tendsto_toReal (show (1:ℝ≥0∞)≠∞ by norm_num)).comp h
  simpa [tailProb,measureReal_def,Function.comp_def] using h'

/-- Actual probability continuity from above for closed radius tails at
any given v, including atoms. -/
theorem closed_tail_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ) :
    Tendsto (fun j=>tailProb μ (v-radiusEpsilon j)) atTop (𝓝 (tailProb μ v)) := by
  have hm : Antitone (fun j=>Ici (v-radiusEpsilon j)) := fun _ _ h=>Ici_subset_Ici.mpr (sub_le_sub_left (radiusEpsilon_anti h) v)
  have hi : (⋂ j,Ici (v-radiusEpsilon j))=Ici v := by
    ext x;constructor
    · intro hx
      by_contra! h
      have hxlt : x<v := lt_of_not_ge (show ¬v≤x from h)
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0<v-x from sub_pos.mpr hxlt)
      have hh := mem_iInter.mp hx j
      change v-radiusEpsilon j≤x at hh
      change radiusEpsilon j<v-x at hj
      linarith
    · intro hx
      exact mem_iInter.mpr fun j=> (sub_le_self v (radiusEpsilon_pos j).le).trans hx
  have h := tendsto_measure_iInter_atTop (μ:=μ) (fun _=>measurableSet_Ici.nullMeasurableSet) hm ⟨0,measure_ne_top μ _⟩
  rw [hi] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h

section Scalar
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
variable (hi : ∀ g : ℝ→ℝ,Continuous g→Integrable g μ)

theorem stopLoss_nonneg (v : ℝ) : 0≤stopLoss μ v := integral_nonneg fun _=>le_max_right _ _

include hi

/-- The stop-loss/truncation identity at every actual radius. -/
theorem min_stopLoss (hmean : ∫ r,r ∂μ=1) (v : ℝ) :
    (∫ r,min r v ∂μ)=1-stopLoss μ v := by
  have he : (fun r : ℝ=>min r v+max (r-v) 0)=fun r=>r := by
    funext r;rcases le_or_gt r v with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h.le,max_eq_left (sub_nonneg.mpr h.le)];ring
  have hh := integral_add (hi (fun r=>min r v) (continuous_id.min continuous_const)) (hi (fun r=>max (r-v) 0) ((continuous_id.sub continuous_const).max continuous_const))
  rw [he,hmean] at hh
  unfold stopLoss
  linarith

theorem stopLoss_lower (hmean : ∫ r,r ∂μ=1) (v : ℝ) : 1-v≤stopLoss μ v := by
  have hh := integral_mono (hi (fun r=>r-v) (continuous_id.sub continuous_const))
    (hi (fun r=>max (r-v) 0) ((continuous_id.sub continuous_const).max continuous_const)) (fun r=>le_max_left _ _)
  have hI : Integrable (fun r : ℝ=>r) μ := hi _ continuous_id
  rw [integral_sub hI (integrable_const v),hmean,integral_const] at hh
  simpa [stopLoss] using hh

/-- Lower truncation bound by ε times the actual surviving mass. -/
theorem min_tail_lower (hpos : ∀ᵐ r ∂μ,0<r) {e : ℝ} (he : 0≤e) :
    e*tailProb μ e≤∫ r,min r e ∂μ := by
  let F := (Ici e).indicator (fun _ : ℝ=>e)
  have hFi : Integrable F μ := (integrable_const e).indicator measurableSet_Ici
  have hcmp : ∀ᵐ r ∂μ,F r≤min r e := by
    filter_upwards [hpos] with r hr
    by_cases h : r∈Ici e
    · change (Ici e).indicator (fun _ : ℝ=>e) r≤min r e
      rw [indicator_of_mem h,min_eq_right h]
    · change (Ici e).indicator (fun _ : ℝ=>e) r≤min r e
      rw [indicator_of_notMem h];exact le_min hr.le he
  have hh := integral_mono_ae hFi (hi _ (continuous_id.min continuous_const)) hcmp
  unfold F at hh
  rw [integral_indicator measurableSet_Ici,integral_const,smul_eq_mul] at hh
  simpa [tailProb,mul_comm] using hh

/-- Difference of stop-loss function levels is no greater than the
ordinary actual tail at the lower level times the interval length. -/
theorem stopLoss_difference {v e : ℝ} (he : 0≤e) :
    stopLoss μ (v-e)-stopLoss μ v≤e*tailProb μ (v-e) := by
  let G := (Ici (v-e)).indicator (fun _ : ℝ=>e)
  have hGi : Integrable G μ := (integrable_const e).indicator measurableSet_Ici
  have hf : Integrable (fun r=>max (r-(v-e)) 0-max (r-v) 0) μ :=
    (hi _ ((continuous_id.sub continuous_const).max continuous_const)).sub (hi _ ((continuous_id.sub continuous_const).max continuous_const))
  have hle (r : ℝ) : max (r-(v-e)) 0-max (r-v) 0≤G r := by
    by_cases h : r∈Ici (v-e)
    · change max (r-(v-e)) 0-max (r-v) 0≤(Ici (v-e)).indicator (fun _ : ℝ=>e) r
      rw [indicator_of_mem h,max_eq_left (sub_nonneg.mpr h)]
      linarith [le_max_left (r-v) 0]
    · change max (r-(v-e)) 0-max (r-v) 0≤(Ici (v-e)).indicator (fun _ : ℝ=>e) r
      have hh : r≤v-e := (lt_of_not_ge h).le
      rw [indicator_of_notMem h,max_eq_right (sub_nonpos.mpr hh)]
      linarith [le_max_right (r-v) 0]
  have hh := integral_mono hf hGi hle
  unfold G at hh
  rw [integral_sub (hi (fun r=>max (r-(v-e)) 0) ((continuous_id.sub continuous_const).max continuous_const)) (hi (fun r=>max (r-v) 0) ((continuous_id.sub continuous_const).max continuous_const)),integral_indicator measurableSet_Ici,integral_const,smul_eq_mul] at hh
  simpa [stopLoss,tailProb,mul_comm] using hh

/-- Actual erosion exponential upper bound from genuine log-concavity
from zero, using probability continuity rather than postulating a
differentiable radius density. -/
theorem stopLoss_exp_bound (hpos : ∀ᵐ r ∂μ,0<r) (hmean : ∫ r,r ∂μ=1)
    (hLC : ∀ v,0≤v→∀ a,0<a→a<1→(stopLoss μ v)^a≤stopLoss μ (a*v))
    {v : ℝ} (hv : 0≤v) : stopLoss μ v≤Real.exp (-v) := by
  rcases eq_or_lt_of_le hv with h0|h0
  · rw [←h0,neg_zero,Real.exp_zero]
    have h := min_stopLoss μ hi hmean 0
    have he : (∫ r,min r 0 ∂μ)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hpos] with r hr
      exact min_eq_right hr.le
    rw [he] at h
    linarith
  rcases eq_or_lt_of_le (stopLoss_nonneg μ v) with hz|hz
  · rw [←hz];exact Real.exp_nonneg _
  have ht : Tendsto (fun j=>-v*tailProb μ (radiusEpsilon j)) atTop (𝓝 (-v)) := by
    simpa only [mul_one] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>-v) atTop (𝓝 (-v))).mul (positive_tail_limit μ hpos)
  have hsmall := radiusEpsilon_limit.eventually_lt_const h0
  have hineq : ∀ᶠ j in atTop,Real.log (stopLoss μ v)≤-v*tailProb μ (radiusEpsilon j) := by
    filter_upwards [hsmall] with j hj
    let e := radiusEpsilon j
    have he : 0<e := radiusEpsilon_pos j
    let a := e/v
    have ha : 0<a := div_pos he h0
    have ha1 : a<1 := (div_lt_one h0).mpr hj
    have h := hLC v hv a ha ha1
    have hav : a*v=e := by dsimp [a];field_simp [h0.ne']
    rw [hav] at h
    have hFpos := (Real.rpow_pos_of_pos hz a).trans_le h
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hz a) h
    rw [Real.log_rpow hz] at hlog
    have hupper := Real.log_le_sub_one_of_pos hFpos
    have hmin := min_tail_lower μ hi hpos he.le
    rw [min_stopLoss μ hi hmean e] at hmin
    have hi' : a*Real.log (stopLoss μ v)≤-e*tailProb μ e := by linarith
    have heq : a*(-v*tailProb μ e)= -e*tailProb μ e := by
      calc
        _ = -(a*v)*tailProb μ e := by ring
        _ = _ := by rw [hav]
    apply (mul_le_mul_left ha).mp
    rw [heq]
    exact hi'
  have hlog := le_of_tendsto_of_tendsto tendsto_const_nhds ht hineq
  exact (Real.log_le_iff_le_exp hz).mp hlog

end Scalar

end AcuteSets
