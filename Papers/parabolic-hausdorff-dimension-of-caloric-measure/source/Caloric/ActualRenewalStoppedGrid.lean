import Caloric.ActualRenewalStoppedCountable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual arbitrary finite real stopping-time hazard by upper grid
rounding, *without* assuming a strong-Markov theorem for renewal
clocks. The next positive physical delay decreases on the same gap.
This allows Fatou at the genuine random start and arbitrary stopped
nonnegative measurable input and horizon. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 700000

def renewalGridTime (n:ℕ)(k:ℤ):ℝ:=(k:ℝ)/(n+1:ℕ)
def renewalGridIndex (n:ℕ)(t:ℝ):ℤ:=⌈((n+1:ℕ):ℝ)*t⌉
def renewalGridApprox (n:ℕ)(t:ℝ):ℝ:=renewalGridTime n (renewalGridIndex n t)

theorem renewalGridIndex_measurable (n:ℕ):Measurable (renewalGridIndex n):=
  Int.measurable_ceil.comp (measurable_const.mul measurable_id)

theorem renewalGridTime_mono (n:ℕ):Monotone (renewalGridTime n):=by
  intro i j hij
  unfold renewalGridTime
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

theorem renewalGrid_cell_iff (n:ℕ)(k:ℤ)(t:ℝ):
    renewalGridIndex n t=k↔renewalGridTime n (k-1)<t∧t≤renewalGridTime n k:=by
  unfold renewalGridIndex renewalGridTime
  rw [Int.ceil_eq_iff,div_lt_iff₀ (by positivity:0<((n+1:ℕ):ℝ)),
    le_div_iff₀ (by positivity:0<((n+1:ℕ):ℝ)),Int.cast_sub,Int.cast_one]
  simp only [mul_comm t]

theorem renewalGrid_error (n:ℕ)(t:ℝ):
    t≤renewalGridApprox n t∧renewalGridApprox n t-t<1/((n+1:ℕ):ℝ):=by
  let a:=((n+1:ℕ):ℝ)*t
  let k:=renewalGridIndex n t
  have hLo:a≤(k:ℝ):=Int.le_ceil a
  have hHi:(k:ℝ)<a+1:=Int.ceil_lt_add_one a
  have hPos:0<((n+1:ℕ):ℝ):=by positivity
  change t≤(k:ℝ)/((n+1:ℕ):ℝ)∧(k:ℝ)/((n+1:ℕ):ℝ)-t<1/((n+1:ℕ):ℝ)
  constructor
  · exact (le_div_iff₀ hPos).2 (by simpa [a,mul_comm] using hLo)
  · rw [sub_lt_iff_lt_add]
    calc
      _<(a+1)/((n+1:ℕ):ℝ):=div_lt_div_of_pos_right hHi hPos
      _=_:=by unfold a;field_simp <;> ring

/-- Localized grid-cell input is past-measurable, by actual
chronology and the stopped-event measurability condition. -/
theorem renewal_grid_cell_stopped_measurable
    {E:Type*}[MeasurableSpace E][Zero E]
    (τ:RenewalPhase→ℝ)(hτ:∀t,MeasurableSet[renewalPastFiltration t] {w|τ w≤t})
    (G:RenewalPhase→E)(hG:∀t,Measurable[renewalPastFiltration t] ({w|τ w≤t}.indicator G))
    (n:ℕ)(k:ℤ):
    Measurable[renewalPastFiltration (renewalGridTime n k)]
      (((fun w=>renewalGridIndex n (τ w))⁻¹' {k}).indicator G):=by
  let u:=renewalGridTime n (k-1)
  let t:=renewalGridTime n k
  have hut:u≤t:=renewalGridTime_mono n (by omega)
  have hOld:MeasurableSet[renewalPastFiltration t] {w|τ w≤u}:=
    (renewalPastFiltration.mono hut) _ (hτ u)
  have he:((fun w=>renewalGridIndex n (τ w))⁻¹' {k}).indicator G=
      ({w|τ w≤u}ᶜ).indicator ({w|τ w≤t}.indicator G):=by
    funext w
    have H:renewalGridIndex n (τ w)=k↔u<τ w∧τ w≤t:=renewalGrid_cell_iff n k (τ w)
    by_cases h1:u<τ w
    · have h1':¬τ w≤u:=not_le.mpr h1
      by_cases h2:τ w≤t <;> simp [Set.indicator,H,h1,h1',h2]
    · have h1':τ w≤u:=le_of_not_gt h1
      by_cases h2:τ w≤t <;> simp [Set.indicator,H,h1,h1',h2]
  rw [he]
  exact (hG t).indicator hOld.compl

set_option maxHeartbeats 1500000 in
theorem renewalNextDelay_comp_measurable {X:Type*}[MeasurableSpace X]
    {T:X→ℝ}{W:X→RenewalPhase}(hT:Measurable T)(hW:Measurable W):
    Measurable (fun x=>renewalNextDelay (T x) (W x)):=by
  intro s hs
  have hp:Measurable (fun x:X=>(T x,W x)):=hT.prodMk hW
  have hS:MeasurableSet ((fun v:ℝ×RenewalPhase=>renewalNextDelay v.1 v.2) ⁻¹' s):=
    renewalNextDelay_joint_measurable hs
  change MeasurableSet ((fun x:X=>(T x,W x)) ⁻¹'
    ((fun v:ℝ×RenewalPhase=>renewalNextDelay v.1 v.2) ⁻¹' s))
  exact hp hS

end Caloric.Actual
