import R256.ActualSparseBilinear
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Genuine finite-level Doob Lp budget from the already checked weak
L1 theorem: truncate the actual terminal input at t/2, then perform
power layer-cake under the original measure and density g dμ.
No conditional Jensen for arbitrary positive exponents is needed. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
variable {Ω : Type*} [MeasurableSpace Ω]

def actualDoobMax (μ : Measure Ω) (filt : Filtration ℕ ‹_›) (f : Ω→ℝ) (N : ℕ) (x : Ω) : ℝ :=
  max 0 ((Finset.range (N+1)).sup' Finset.nonempty_range_succ (fun n=>μ[f|filt n] x))

theorem actualDoobMax_nonneg (μ : Measure Ω) (filt : Filtration ℕ ‹_›)
    (f : Ω→ℝ) (N : ℕ) (x : Ω) : 0≤actualDoobMax μ filt f N x := le_max_left _ _

theorem actualDoobMax_measurable (μ : Measure Ω) (filt : Filtration ℕ ‹_›)
    (f : Ω→ℝ) (N : ℕ) : Measurable (actualDoobMax μ filt f N) := by
  let H := fun x=>((Finset.range (N+1)).sup' Finset.nonempty_range_succ (fun n=>μ[f|filt n] x))
  have hH : Measurable H := Finset.measurable_range_sup'' (n:=N) (f:=fun n=>μ[f|filt n]) (fun n _=>(stronglyMeasurable_condExp.mono (filt.le n)).measurable)
  exact (measurable_const (a:= (0:ℝ))).max hH

theorem actualDoobMax_ge (μ : Measure Ω) (filt : Filtration ℕ ‹_›)
    (f : Ω→ℝ) (N n : ℕ) (hn : n≤N) (x : Ω) :
    μ[f|filt n] x≤actualDoobMax μ filt f N x :=
  (Finset.le_sup' (fun n=>μ[f|filt n] x) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)

theorem actualDoobMax_tail (μ : Measure Ω) (filt : Filtration ℕ ‹_›)
    (f : Ω→ℝ) (N : ℕ) {t : ℝ} (ht : 0<t) :
    {x|t<actualDoobMax μ filt f N x}={x|∃ n≤N,t<μ[f|filt n] x} := by
  ext x
  unfold actualDoobMax
  simp only [mem_setOf_eq,lt_max_iff,not_lt_of_ge ht.le,false_or,Finset.lt_sup'_iff,Finset.mem_range]
  exact exists_congr (fun n=>by rw [Nat.lt_succ_iff])

theorem actualDoobMax_trunc_weak (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ ‹_›) (f : Ω→ℝ) (hf : Integrable f μ)
    (hfm : Measurable f) (hfn : ∀ x,0≤f x) (N : ℕ) {t : ℝ} (ht : 0<t) :
    ENNReal.ofReal (t/2)*μ {x|t<actualDoobMax μ filt f N x}≤
      (μ.withDensity (fun x=>ENNReal.ofReal (f x))) {x|t<2*f x} := by
  let D := {x|t/2<f x}
  let g := D.indicator f
  let h := Dᶜ.indicator f
  have hD : MeasurableSet D := measurableSet_lt measurable_const hfm
  have hgi : Integrable g μ := hf.indicator hD
  have hhi : Integrable h μ := hf.indicator hD.compl
  have hg0 (x : Ω) : 0≤g x := by
    by_cases H : x∈D <;> simp [g,H,hfn x]
  have hhbd (x : Ω) : h x≤t/2 := by
    by_cases H : x∈D
    · simp [h,H]; positivity
    · have H' : f x≤t/2 := le_of_not_gt H
      simpa [h,H] using H'
  have hsplit : f=g+h := by
    funext x
    by_cases H : x∈D <;> simp [g,h,H]
  have hce (n : ℕ) : ∀ᵐ x ∂μ,μ[f|filt n] x≤μ[g|filt n] x+t/2 := by
    have H := condExp_mono (m:=filt n) hhi (integrable_const (t/2)) (Eventually.of_forall hhbd)
    rw [condExp_const (filt.le n)] at H
    have HE : μ[f|filt n]=ᵐ[μ] μ[g|filt n]+μ[h|filt n] := by
      nth_rewrite 1 [hsplit]
      exact condExp_add hgi hhi _
    filter_upwards [H,HE] with x hx hxe
    rw [hxe]
    exact add_le_add_left hx _
  have hinc : μ {x|t<actualDoobMax μ filt f N x}≤μ {x|∃ n≤N,t/2<μ[g|filt n] x} := by
    rw [actualDoobMax_tail μ filt f N ht]
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr hce] with x hh hx
    obtain ⟨n,hn,htn⟩ := hx
    exact ⟨n,hn,by linarith [hh n]⟩
  have hweak := actual_doob_condExp_weak μ filt g hgi hg0 N (show 0<t/2 by positivity)
  have hη : (μ.withDensity (fun x=>ENNReal.ofReal (f x))) {x|t<2*f x}=
      ENNReal.ofReal (∫ x,g x ∂μ) := by
    have he : {x|t<2*f x}=D := by ext x; change t<2*f x ↔ t/2<f x; constructor <;> intro H <;> linarith
    rw [he,withDensity_apply _ hD,←ofReal_integral_eq_lintegral_ofReal hf.integrableOn
      (Eventually.of_forall hfn),←integral_indicator hD]
  calc
    _ ≤ ENNReal.ofReal (t/2)*μ {x|∃ n≤N,t/2<μ[g|filt n] x} := mul_le_mul_left' hinc _
    _ ≤ ENNReal.ofReal (t/2)*ENNReal.ofReal ((∫ x,g x ∂μ)/(t/2)) := mul_le_mul_left' hweak _
    _ = _ := by
      rw [←ENNReal.ofReal_mul (by positivity),hη]
      congr 1
      exact mul_div_cancel₀ _ (by positivity)

theorem actual_power_layercake (μ : Measure Ω) (g : Ω→ℝ) (hgm : Measurable g)
    (hgn : ∀ x,0≤g x) {r : ℝ} (hr : 0<r) :
    (∫⁻ x,ENNReal.ofReal (g x^r) ∂μ)=
      ∫⁻ t in Ioi (0:ℝ),μ {x|t<g x}*ENNReal.ofReal (r*t^(r-1)) := by
  have hI (t : ℝ) (ht : 0<t) : IntervalIntegrable (fun t:ℝ=>r*t^(r-1)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=t) (by linarith : -1<r-1)).const_mul r
  have H := lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hgn) hgm.aemeasurable hI
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
        exact mul_nonneg hr.le (Real.rpow_nonneg ht.le _))
  have he (x : Ω) : (∫ t in (0:ℝ)..g x,r*t^(r-1))=g x^r := by
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1<r-1)),
      show r-1+1=r by ring,Real.zero_rpow hr.ne',sub_zero]
    exact mul_div_cancel₀ _ hr.ne'
  simpa only [he] using H

theorem actual_doob_strong_rpow (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ ‹_›) (f : Ω→ℝ) (hf : Integrable f μ)
    (hfm : Measurable f) (hfn : ∀ x,0≤f x) (N : ℕ) {p : ℝ} (hp : 1<p) :
    (∫⁻ x,ENNReal.ofReal (actualDoobMax μ filt f N x^p) ∂μ)≤
      ENNReal.ofReal ((2:ℝ)^p*p/(p-1))*(∫⁻ x,ENNReal.ofReal (f x^p) ∂μ) := by
  let g := actualDoobMax μ filt f N
  let ν := μ.withDensity (fun x=>ENNReal.ofReal (f x))
  let h := fun x=>2*f x
  let c := 2*p/(p-1)
  have hc : 0<c := by dsimp [c]; exact div_pos (mul_pos (by norm_num) (by linarith)) (sub_pos.mpr hp)
  have hp0 : 0<p := by linarith
  have hq : 0<p-1 := sub_pos.mpr hp
  have hhm : Measurable h := measurable_const.mul hfm
  have hhn (x : Ω) : 0≤h x := mul_nonneg (by norm_num) (hfn x)
  have htail : (∫⁻ t in Ioi (0:ℝ),μ {x|t<g x}*ENNReal.ofReal (p*t^(p-1)))≤
      ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal c*(ν {x|t<h x}*ENNReal.ofReal ((p-1)*t^(p-2))) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have ht0 : 0<t := ht
    have hh := actualDoobMax_trunc_weak μ filt f hf hfm hfn N ht0
    have hcoef : p*t^(p-1)=(t/2)*(c*((p-1)*t^(p-2))) := by
      dsimp [c]
      have he : t^(p-1)=t*t^(p-2) := by
        rw [show p-1=1+(p-2) by ring,Real.rpow_add ht0,Real.rpow_one]
      rw [he]
      field_simp <;> ring
    rw [hcoef,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hc.le]
    calc
      _ = ENNReal.ofReal c*((ENNReal.ofReal (t/2)*μ {x|t<g x})*ENNReal.ofReal ((p-1)*t^(p-2))) := by ac_rfl
      _ ≤ _ := mul_le_mul_left' (mul_le_mul_right' hh _) _
  have hmTail : Measurable (fun t:ℝ=>ν {x|t<h x}*ENNReal.ofReal ((p-1)*t^(p-2))) :=
    (show Antitone (fun t:ℝ=>ν {x|t<h x}) from fun t s hts=>measure_mono (fun x hx=>hts.trans_lt hx)).measurable.mul
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _)))
  rw [actual_power_layercake μ g (actualDoobMax_measurable _ _ _ _) (actualDoobMax_nonneg _ _ _ _) hp0]
  apply htail.trans
  rw [lintegral_const_mul _ hmTail]
  simp_rw [show p-2=p-1-1 by ring]
  rw [←actual_power_layercake ν h hhm hhn hq]
  have hη : (∫⁻ x,ENNReal.ofReal (h x^(p-1)) ∂ν)=
      ENNReal.ofReal ((2:ℝ)^(p-1))*(∫⁻ x,ENNReal.ofReal (f x^p) ∂μ) := by
    change (∫⁻ x,ENNReal.ofReal (h x^(p-1)) ∂μ.withDensity (fun x=>ENNReal.ofReal (f x)))=_
    rw [lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>ENNReal.ofReal (f x))
      (g:=fun x=>ENNReal.ofReal (h x^(p-1))) (ENNReal.measurable_ofReal.comp hfm)
      (ENNReal.measurable_ofReal.comp (hhm.pow_const _)),
]
    rw [←lintegral_const_mul (f:=fun x=>ENNReal.ofReal (f x^p)) _
      (ENNReal.measurable_ofReal.comp (hfm.pow_const p))]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (f x)*ENNReal.ofReal (h x^(p-1))=
      ENNReal.ofReal ((2:ℝ)^(p-1))*ENNReal.ofReal (f x^p)
    rw [←ENNReal.ofReal_mul (hfn x),←ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)]
    congr 1
    dsimp [h]
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (hfn x)]
    have he : f x*f x^(p-1)=f x^p := by
      by_cases hz : f x=0
      · simp [hz,Real.zero_rpow hp0.ne',Real.zero_rpow hq.ne']
      · nth_rewrite 1 [←Real.rpow_one (f x)]
        rw [←Real.rpow_add (lt_of_le_of_ne (hfn x) (Ne.symm hz)),show 1+(p-1)=p by ring]
    rw [←mul_left_comm,he]
  rw [hη,←mul_assoc,←ENNReal.ofReal_mul hc.le]
  have hcoef : c*(2:ℝ)^(p-1)=(2:ℝ)^p*p/(p-1) := by
    dsimp [c]
    rw [show p=1+(p-1) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
    ring_nf
  rw [hcoef]

end
end R256.Actual
