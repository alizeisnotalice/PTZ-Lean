import Caloric.ActualRenewalClock
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.CDF

/-! Actual exponential waiting-time algebra. No memorylessness
premise: the exact survival function follows from Mathlib's proved
CDF, and the cutoff conditioning is a literal measurable event. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Set Real MeasureTheory ProbabilityTheory

theorem unitExponential_tail_nonnegative {t:ℝ}(ht:0≤t):
    unitExponential (Ioi t)=ENNReal.ofReal (exp (-t)):=by
  have hCDF:unitExponential (Iic t)=ENNReal.ofReal (1-exp (-t)):=by
    rw [←ofReal_cdf unitExponential t]
    unfold unitExponential
    rw [cdf_expMeasure_eq (by norm_num:0<(1:ℝ)),if_pos ht,one_mul]
  have hE:exp (-t)≤1:=exp_le_one_iff.mpr (by linarith)
  rw [←compl_Iic,measure_compl measurableSet_Iic (measure_ne_top _ _),
    measure_univ,hCDF,←ENNReal.ofReal_one,
    ←ENNReal.ofReal_sub 1 (sub_nonneg.mpr hE)]
  congr 1 <;> ring

def renewalOrdinaryGap (x:ℝ):ℝ:=26+max 0 x

def renewalGapTail (u:ℝ):Set ℝ:={x|u<renewalOrdinaryGap x}

theorem renewalGapTail_measurable (u:ℝ):MeasurableSet (renewalGapTail u):=
  measurableSet_lt measurable_const (by unfold renewalOrdinaryGap;fun_prop)

theorem renewalGapTail_mono {u v:ℝ}(h:u≤v):renewalGapTail v⊆renewalGapTail u:=
  fun _ hx=>h.trans_lt hx

/-- The actual shifted exponential distribution has survival
exp(-max(0,u-26)); the strict endpoint u=26 is exact too. -/
theorem renewal_ordinary_gap_tail (u:ℝ):
    unitExponential (renewalGapTail u)=ENNReal.ofReal (exp (-max 0 (u-26))):=by
  by_cases hu:u<26
  · have he:renewalGapTail u=univ:=by
      ext x
      simp only [renewalGapTail,renewalOrdinaryGap,mem_setOf_eq,mem_univ,iff_true]
      linarith [le_max_left 0 x]
    rw [he,measure_univ,max_eq_left (by linarith: u-26≤0),neg_zero,exp_zero,ENNReal.ofReal_one]
  · have h:0≤u-26:=by linarith
    have he:renewalGapTail u=Ioi (u-26):=by
      ext x
      change u<26+max 0 x ↔ u-26<x
      by_cases hx:0≤x
      · rw [max_eq_right hx];constructor <;> intro hh <;> linarith
      · rw [max_eq_left (le_of_not_ge hx)]
        constructor <;> intro hh <;> linarith
    rw [he,max_eq_right h,unitExponential_tail_nonnegative h]

def renewalHazardDuration (u d:ℝ):ℝ:=max 0 (d-max 0 (26-u))

theorem renewalHazardDuration_bounds (u:ℝ){d:ℝ}(hd:0≤d):
    0≤renewalHazardDuration u d∧renewalHazardDuration u d≤d:=by
  unfold renewalHazardDuration
  exact ⟨le_max_left _ _,max_le hd (sub_le_self _ (le_max_left _ _))⟩

theorem renewalGap_defect_identity (u:ℝ){d:ℝ}(hd:0≤d):
    max 0 (u+d-26)=max 0 (u-26)+renewalHazardDuration u d:=by
  unfold renewalHazardDuration
  by_cases hu:26≤u
  · rw [max_eq_left (by linarith:26-u≤0),sub_zero,max_eq_right hd,
      max_eq_right (by linarith:0≤u-26),max_eq_right (by linarith:0≤u+d-26)]
    ring
  · rw [max_eq_right (by linarith:0≤26-u),max_eq_left (by linarith:u-26≤0),zero_add]
    congr 1 <;> ring

/-- Memoryless hazard, including the deterministic blocked age.
The conditional survival factor is exact, not just an inequality. -/
theorem renewal_gap_conditional_survival (u:ℝ){d:ℝ}(hd:0≤d):
    unitExponential (renewalGapTail (u+d))=
      unitExponential (renewalGapTail u)*
        ENNReal.ofReal (exp (-renewalHazardDuration u d)):=by
  rw [renewal_ordinary_gap_tail,renewal_ordinary_gap_tail,
    renewalGap_defect_identity u hd,←ENNReal.ofReal_mul (exp_nonneg _)]
  congr 1
  rw [←Real.exp_add]
  congr 1 <;> ring

def renewalGapRace (u d:ℝ):Set ℝ:=renewalGapTail u\renewalGapTail (u+d)

theorem renewalGapRace_measurable (u d:ℝ):MeasurableSet (renewalGapRace u d):=
  (renewalGapTail_measurable u).diff (renewalGapTail_measurable (u+d))

theorem renewalGapRace_iff (x u d:ℝ):
    x∈renewalGapRace u d ↔ u<renewalOrdinaryGap x∧renewalOrdinaryGap x≤u+d:=by
  simp [renewalGapRace,renewalGapTail,not_lt]

/-- Actual ordinary-gap race under age conditioning: this is the
sharp state-dependent answer, not an assumed Poisson proposal law. -/
theorem renewal_gap_race_exact (u:ℝ){d:ℝ}(hd:0≤d):
    unitExponential (renewalGapRace u d)=unitExponential (renewalGapTail u)*
      ENNReal.ofReal (1-exp (-renewalHazardDuration u d)):=by
  have hSub:renewalGapTail (u+d)⊆renewalGapTail u:=renewalGapTail_mono (le_add_of_nonneg_right hd)
  rw [renewalGapRace,measure_sdiff hSub (renewalGapTail_measurable _).nullMeasurableSet (measure_ne_top _ _),
    renewal_gap_conditional_survival u hd,renewal_ordinary_gap_tail,
    ←ENNReal.ofReal_mul (exp_nonneg _),
    ←ENNReal.ofReal_sub _ (mul_nonneg (exp_nonneg _) (exp_nonneg _)),
    ←ENNReal.ofReal_mul (exp_nonneg _)]
  congr 1 <;> ring

/-- In particular, ignoring the already elapsed deterministic
blocked age can only enlarge the chance of an accepted onset. -/
theorem renewal_gap_race_bound (u:ℝ){d:ℝ}(hd:0≤d):
    unitExponential (renewalGapRace u d)≤unitExponential (renewalGapTail u)*
      ENNReal.ofReal (1-exp (-d)):=by
  rw [renewal_gap_race_exact u hd]
  apply mul_le_mul_right
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left
    (Real.exp_le_exp.mpr (neg_le_neg (renewalHazardDuration_bounds u hd).2)) _)

end Caloric.Actual
