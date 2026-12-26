import R256.ActualWeightedBayes
import Mathlib.Analysis.Convex.Deriv

/-! Real negative-power masked conditional Jensen on the actual
indicator of a good set. Tangents are checked on a countable dense
positive domain and then extended by continuity. No placeholder
conditional Jensen theorem or independent mask distribution is used. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem actual_convexOn_negative_rpow {q : ℝ} (hq : q≤0) :
    ConvexOn ℝ (Ioi 0) (fun t:ℝ=>t^q) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
  · intro t ht
    exact (Real.hasDerivAt_rpow_const (p:=q) (Or.inl (ne_of_gt ht))).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact (Real.hasDerivAt_rpow_const (p:=q) (Or.inl (ne_of_gt ht))).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(Real.hasDerivAt_rpow_const (p:=q) (Or.inl (ne_of_gt hx))).deriv,
      (Real.hasDerivAt_rpow_const (p:=q) (Or.inl (ne_of_gt hy))).deriv]
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith : q-1≤0)) hq

theorem actual_negative_rpow_tangent {q t x : ℝ} (hq : q≤0) (ht : 0<t) (hx : 0<x) :
    t^q+q*t^(q-1)*(x-t)≤x^q := by
  have hc := actual_convexOn_negative_rpow hq
  by_cases he : t=x
  · simp [he]
  rcases lt_or_gt_of_ne he with H|H
  · have hh := hc.le_slope_of_hasDerivAt ht hx H
      (Real.hasDerivAt_rpow_const (p:=q) (Or.inl ht.ne'))
    rw [slope_def_field] at hh
    have h := (le_div_iff₀ (sub_pos.mpr H)).1 hh
    linarith
  · have hh := hc.slope_le_of_hasDerivAt hx ht H
      (Real.hasDerivAt_rpow_const (p:=q) (Or.inl ht.ne'))
    rw [slope_def_field] at hh
    have h := (div_le_iff₀ (sub_pos.mpr H)).1 hh
    linarith

variable {Ω : Type*} {m m0 : MeasurableSpace Ω}

/-- Masked expectation of a positive variable and its genuine negative
power. This formula is the normalized Jensen step before the sparse
good-mass lower bound is inserted. -/
theorem actual_condExp_masked_negpow (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (E : Set Ω) (hE : MeasurableSet[m0] E)
    (w : Ω→ℝ) (hw : ∀ x,0<w x) (hwi : Integrable w μ)
    {q : ℝ} (hq : q≤0) (hqi : Integrable (fun x=>w x^q) μ) :
    ∀ᵐ x ∂μ, 0<μ[E.indicator (fun _=>1:Ω→ℝ)|m] x→
      0<μ[E.indicator w|m] x→
      μ[E.indicator (fun _=>1:Ω→ℝ)|m] x*
        (μ[E.indicator w|m] x/μ[E.indicator (fun _=>1:Ω→ℝ)|m] x)^q≤
        μ[E.indicator (fun x=>w x^q)|m] x := by
  let B := μ[E.indicator (fun _=>1:Ω→ℝ)|m]
  let X := μ[E.indicator w|m]
  let Y := μ[E.indicator (fun x=>w x^q)|m]
  let J := E.indicator (fun _=>1:Ω→ℝ)
  let I := E.indicator w
  let A := E.indicator (fun x=>w x^q)
  let u := denseSeq (Ioi (0:ℝ))
  have hJi : Integrable J μ := (integrable_const (1:ℝ)).indicator hE
  have hIi : Integrable I μ := hwi.indicator hE
  have hAi : Integrable A μ := hqi.indicator hE
  have hdir (k : ℕ) : ∀ᵐ x ∂μ,
      ((u k:ℝ)^q-q*(u k:ℝ)^((q:ℝ)-1)*(u k:ℝ))*B x
        +(q*(u k:ℝ)^(q-1))*X x≤Y x := by
    let t := (u k:ℝ)
    let c := t^q-q*t^(q-1)*t
    let d := q*t^(q-1)
    let g := fun x=>c*J x+d*I x
    have hgi : Integrable g μ := (hJi.const_mul c).add (hIi.const_mul d)
    have hpoint (x : Ω) : g x≤A x := by
      by_cases hx : x∈E
      · have hh := actual_negative_rpow_tangent hq (u k).property (hw x)
        simp [g,J,I,A,hx,c,d]
        linarith
      · simp [g,J,I,A,hx]
    have h1 := condExp_mono (m:=m) hgi hAi (Eventually.of_forall hpoint)
    have h2 := condExp_add (hJi.const_mul c) (hIi.const_mul d) m
    have h3 := condExp_smul (μ:=μ) (m:=m) c J
    have h4 := condExp_smul (μ:=μ) (m:=m) d I
    filter_upwards [h1,h2,h3,h4] with x h1x h2x h3x h4x
    change μ[g|m] x≤Y x at h1x
    change μ[g|m] x=μ[fun x=>c*J x|m] x+μ[fun x=>d*I x|m] x at h2x
    change μ[fun x=>c*J x|m] x=c*B x at h3x
    change μ[fun x=>d*I x|m] x=d*X x at h4x
    rwa [h2x,h3x,h4x] at h1x
  filter_upwards [ae_all_iff.mpr hdir] with x hx hb hX
  have hh : ∀ t:Ioi (0:ℝ),( (t:ℝ)^q-q*(t:ℝ)^(q-1)*(t:ℝ))*B x+
       (q*(t:ℝ)^(q-1))*X x≤Y x := by
    intro t
    refine (denseRange_denseSeq (Ioi (0:ℝ))).induction_on
      (p:=fun t:Ioi (0:ℝ)=>((t:ℝ)^q-q*(t:ℝ)^(q-1)*(t:ℝ))*B x+(q*(t:ℝ)^(q-1))*X x≤Y x) t ?_ hx
    apply isClosed_le _ continuous_const
    have hpow (a : ℝ) : Continuous (fun t:Ioi (0:ℝ)=>(t:ℝ)^a) := by
      apply continuous_iff_continuousAt.2
      intro t
      exact (Real.hasDerivAt_rpow_const (p:=a) (Or.inl (ne_of_gt t.property))).continuousAt.comp
        continuous_subtype_val.continuousAt
    exact (((hpow q).sub ((continuous_const.mul (hpow (q-1))).mul continuous_subtype_val)).mul continuous_const).add
      ((continuous_const.mul (hpow (q-1))).mul continuous_const)
  let t : Ioi (0:ℝ) := ⟨X x/B x,div_pos hX hb⟩
  have ht := hh t
  have he : (t:ℝ)*B x=X x := by
    change X x/B x*B x=X x
    exact div_mul_cancel₀ _ hb.ne'
  change B x*(X x/B x)^q≤Y x
  change ((X x/B x)^q-q*(X x/B x)^(q-1)*(X x/B x))*B x+(q*(X x/B x)^(q-1))*X x≤Y x at ht
  have H : X x/B x*B x=X x := he
  have hcancel : ((X x/B x)^q-q*(X x/B x)^(q-1)*(X x/B x))*B x+
      (q*(X x/B x)^(q-1))*X x=B x*(X x/B x)^q := by
    calc
      _ = B x*(X x/B x)^q+(q*(X x/B x)^(q-1))*(X x-X x/B x*B x) := by ring
      _ = _ := by rw [H,sub_self,mul_zero,add_zero]
  rwa [hcancel] at ht

/-- Positivity of the indicator conditional mass forces positivity of the
masked first moment of a strictly positive variable. -/
theorem actual_condExp_masked_pos (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (E : Set Ω) (hE : MeasurableSet[m0] E)
    (w : Ω→ℝ) (hw : ∀ x,0<w x) (hwi : Integrable w μ) :
    ∀ᵐ x ∂μ,0<μ[E.indicator (fun _=>1:Ω→ℝ)|m] x→0<μ[E.indicator w|m] x := by
  let X := μ[E.indicator w|m]
  let D := {x|X x=0}
  have hD : MeasurableSet[m] D := stronglyMeasurable_condExp.measurable (measurableSet_singleton (0:ℝ))
  have hDm := hm _ hD
  have hwi' := hwi.indicator hE
  have hnon : ∀ x,0≤E.indicator w x := by
    intro x
    by_cases h : x∈E <;> simp [h,(hw x).le]
  have hInt : (∫ x in D,E.indicator w x ∂μ)=0 := by
    rw [←setIntegral_condExp hm hwi' hD]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx=>hx)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall hnon) hwi'.integrableOn).1 hInt
  have hEzero : E.indicator (fun _=>1:Ω→ℝ)=ᵐ[μ.restrict D] 0 := by
    filter_upwards [hzero] with x hx
    by_cases he : x∈E
    · exact False.elim ((hw x).ne' (by simpa [he] using hx))
    · simp [he]
  have hB := (ae_restrict_iff' hDm).1 (condExp_ae_eq_restrict_zero hD hEzero)
  filter_upwards [hB,condExp_nonneg (μ:=μ) (m:=m) (Eventually.of_forall hnon)] with x hx hn hb
  exact lt_of_le_of_ne hn (fun H=>hb.ne' (hx H.symm))

/-- The exact masked sparse negative-power Jensen budget for p≥2
(q=2−p), on any true half-good-mass event. -/
theorem actual_sparse_negpow_half (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (E : Set Ω) (hE : MeasurableSet[m0] E)
    (w : Ω→ℝ) (hw : ∀ x,0<w x) (hwi : Integrable w μ)
    {q : ℝ} (hq : q≤0) (hqi : Integrable (fun x=>w x^q) μ) :
    ∀ᵐ x ∂μ, (1/2:ℝ)≤μ[E.indicator (fun _=>1:Ω→ℝ)|m] x→
      ((1/2:ℝ)^(1-q))*μ[w|m] x^q≤μ[E.indicator (fun x=>w x^q)|m] x := by
  let B := μ[E.indicator (fun _=>1:Ω→ℝ)|m]
  let X := μ[E.indicator w|m]
  let W := μ[w|m]
  let Y := μ[E.indicator (fun x=>w x^q)|m]
  have hmono : X≤ᵐ[μ] W := condExp_mono (hwi.indicator hE) hwi
    (Eventually.of_forall (fun x=>by by_cases h : x∈E <;> simp [h,(hw x).le]))
  filter_upwards [actual_condExp_masked_negpow μ hm E hE w hw hwi hq hqi,
    actual_condExp_masked_pos μ hm E hE w hw hwi,hmono] with x hj hp hX hb
  have hb' : 0<B x := (by norm_num : (0:ℝ)<1/2).trans_le hb
  have hx : 0<X x := hp hb'
  have hW : 0<W x := hx.trans_le hX
  have hj' := hj hb' hx
  change ((1/2:ℝ)^(1-q))*(W x)^q≤Y x
  calc
    _ ≤ (B x)^(1-q)*(X x)^q := mul_le_mul
      (Real.rpow_le_rpow (by norm_num : 0≤(1/2:ℝ)) hb (by linarith))
      (Real.rpow_le_rpow_of_nonpos hx hX hq) (Real.rpow_nonneg hW.le _) (Real.rpow_nonneg hb'.le _)
    _ = B x*(X x/B x)^q := by
      rw [Real.rpow_sub hb' 1 q,Real.rpow_one,Real.div_rpow hx.le hb'.le]; ring
    _ ≤ _ := hj'

/-- A genuine mass test for every adapted measurable test set is
equivalent to the corresponding conditional probability lower bound.
The active event is adapted, the good event need only be measurable. -/
theorem actual_condExp_half_of_budget (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (A E : Set Ω) (hA : MeasurableSet[m] A)
    (hE : MeasurableSet[m0] E)
    (hbudget : ∀ D : Set Ω, MeasurableSet[m] D→(1/2:ℝ≥0∞)*μ (D∩A)≤μ (D∩E)) :
    ∀ᵐ x ∂μ,x∈A→(1/2:ℝ)≤μ[E.indicator (fun _=>1:Ω→ℝ)|m] x := by
  let b := μ[E.indicator (fun _=>1:Ω→ℝ)|m]
  let a := A.indicator (fun _=> (1/2:ℝ))
  have haI : Integrable a μ := (integrable_const _).indicator (hm _ hA)
  have hbI : Integrable b μ := integrable_condExp
  have haM : StronglyMeasurable[m] a := stronglyMeasurable_const.indicator hA
  have hbM : StronglyMeasurable[m] b := stronglyMeasurable_condExp
  have hAE : a≤ᵐ[μ.trim hm] b := by
    apply ae_le_of_forall_setIntegral_le (haI.trim hm haM) (hbI.trim hm hbM)
    intro D hD hfin
    rw [←setIntegral_trim hm haM hD,←setIntegral_trim hm hbM hD]
    change (∫ x in D,A.indicator (fun _=>(1/2:ℝ)) x ∂μ)≤
      ∫ x in D,μ[E.indicator (fun _=>1:Ω→ℝ)|m] x ∂μ
    rw [setIntegral_indicator (hm _ hA),setIntegral_condExp hm ((integrable_const _).indicator hE) hD,
        setIntegral_indicator hE,setIntegral_const,setIntegral_const]
    have H := ENNReal.toReal_mono (measure_ne_top μ _) (hbudget D hD)
    rw [ENNReal.toReal_mul] at H
    norm_num at H
    simpa [measureReal_def,smul_eq_mul,mul_comm] using H
  filter_upwards [ae_le_of_ae_le_trim hAE] with x hx h
  simpa [a,h,b] using hx

end
end R256.Actual
