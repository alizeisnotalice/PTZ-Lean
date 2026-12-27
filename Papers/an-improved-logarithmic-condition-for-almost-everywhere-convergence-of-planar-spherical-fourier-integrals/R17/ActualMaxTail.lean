import R136.ActualWeakAperture
import R17.Foundations

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

def maxReal (α:ℝ) (f:X d→ℝ) (x:X d):ℝ :=
  (R136.posMax α (fun z=>ENNReal.ofReal (f z)) x).toReal

def highPart (f:X d→ℝ) (t:ℝ):X d→ℝ≥0∞ :=
  {x:X d|t/2<f x}.indicator (fun x=>ENNReal.ofReal (f x))

lemma posBallAvg_const (c:ℝ≥0∞) (x:X d) {r:ℝ} (hr:0<r):
    R136.posBallAvg (fun _=>c) x r=c := by
  unfold R136.posBallAvg
  rw [lintegral_const,Measure.restrict_apply_univ,ENNReal.mul_div_cancel_right]
  · exact (measure_ball_pos volume x hr).ne'
  · exact measure_ball_lt_top.ne

/-- A genuine actual maximal tail is controlled by the high part of
the input, with the low part's bounded average accounted for explicitly. -/
theorem actualMax_truncated_level_subset {f:X d→ℝ} {α t:ℝ}
    (hα:0≤α) (ht:0<t):
    {x:X d|t < maxReal α f x}⊆
      {x:X d|ENNReal.ofReal (t/2)<R136.posMax α (highPart f t) x} := by
  intro x hx
  have htop:R136.posMax α (fun z=>ENNReal.ofReal (f z)) x≠⊤:=by
    intro H
    dsimp [maxReal] at hx
    rw [H,ENNReal.toReal_top] at hx
    exact (not_lt_of_ge ht.le) hx
  have H : ENNReal.ofReal t<R136.posMax α (fun z=>ENNReal.ofReal (f z)) x :=
    (ENNReal.ofReal_lt_iff_lt_toReal ht.le htop).mpr hx
  obtain ⟨r,hr,y,hxy,havg⟩:=R136.posMax_witness H
  have hpoint (z:X d):ENNReal.ofReal (f z)≤ENNReal.ofReal (t/2)+highPart f t z:=by
    unfold highPart
    by_cases hz:t/2<f z
    · rw [indicator_of_mem (show z∈{x:X d|t/2<f x} from hz)]
      exact le_add_left (le_refl _)
    · rw [indicator_of_notMem (show z∉{x:X d|t/2<f x} from hz),add_zero]
      exact ENNReal.ofReal_le_ofReal (le_of_not_gt hz)
  have havg2 := R136.posBallAvg_mono y r hpoint
  rw [R136.posBallAvg_add _ _ measurable_const,posBallAvg_const _ y hr] at havg2
  have hlt : ENNReal.ofReal (t/2)<R136.posBallAvg (highPart f t) y r := by
    apply lt_of_not_ge
    intro hn
    have H':ENNReal.ofReal t<ENNReal.ofReal (t/2)+ENNReal.ofReal (t/2):=
      (havg.trans_le havg2).trans_le (add_le_add_left hn _)
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),show t/2+t/2=t by ring] at H'
    exact (lt_irrefl _ H')
  exact hlt.trans_le (R136.posAvg_le_max hr hxy)

theorem actualMax_tail_bound {f:X d→ℝ} (hf:Measurable f) (hfi:Integrable f volume)
    (hfn:∀x,0≤f x) {α:ℝ} (hα:0≤α) {t:ℝ} (ht:0<t):
    volume {x:X d|t < maxReal α f x}≤
      ENNReal.ofReal ((2*((1+α)^d)*(3:ℝ)^d)/t)*
        (∫⁻x in {x|t/2<f x}, ENNReal.ofReal (f x) ∂volume) := by
  have hd:0<d:=by
    obtain ⟨i⟩:=‹Nonempty (Fin d)›
    exact Nat.zero_lt_of_lt i.is_lt
  have hGfin:(∫⁻ z,ENNReal.ofReal (f z) ∂volume)≠⊤:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hfn)]
    exact ENNReal.ofReal_ne_top
  have hHfin:(∫⁻ z,highPart f t z ∂volume)≠⊤:=ne_top_of_le_ne_top hGfin
    (lintegral_mono (fun z=>by
      unfold highPart
      by_cases hz:t/2<f z
      · rw [indicator_of_mem (show z∈{x:X d|t/2<f x} from hz)]
      · rw [indicator_of_notMem (show z∉{x:X d|t/2<f x} from hz)]
        exact zero_le _))
  have Hweak := R136.aperture_weak_11 hd hα (highPart f t) hHfin
    (ENNReal.ofReal_pos.mpr (by positivity : 0<t/2)) ENNReal.ofReal_ne_top
  have H := (measure_mono (actualMax_truncated_level_subset (f:=f) hα ht)).trans Hweak
  have hEq : (∫⁻z,highPart f t z ∂volume) =
      ∫⁻x in {x|t/2<f x},ENNReal.ofReal (f x) ∂volume := by
    unfold highPart
    exact lintegral_indicator (show MeasurableSet {x:X d|t/2<f x} from measurableSet_lt measurable_const hf) _
  rw [hEq] at H
  refine H.trans_eq ?_
  have he : (2*((1+α)^d)*(3:ℝ)^d)/t=((1+α)^d*(3:ℝ)^d)/(t/2):=by ring
  rw [he,ENNReal.ofReal_div_of_pos (by positivity:t/2>0),
    ENNReal.ofReal_mul (pow_nonneg (by linarith :0≤1+α) _),
    ENNReal.ofReal_pow (by norm_num:0≤(3:ℝ))]
  simp only [ENNReal.ofReal_ofNat,div_eq_mul_inv]
  ac_rfl

end
end R17
