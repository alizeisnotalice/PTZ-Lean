import Caloric.ActualLossScalar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The exact scalar cancellation, including leading coefficient one
in Lemma 4 and the integrated-opening receiver of Proposition 1.
Draft; the physical loss and actual integral bounds are separate
proved inputs, not assumptions on the final dimension theorem. -/
noncomputable section
open scoped Topology MeasureTheory
namespace Caloric.Actual
open Set Real MeasureTheory Filter intervalIntegral

/-- exp(-x)≤1−x+x²/2 for nonnegative x, directly from the
first-order exponential bound and the real mean value theorem. -/
theorem exp_neg_quadratic {x : ℝ} (hx : 0≤x) :
    exp (-x)≤1-x+x^2/2 := by
  let g (u : ℝ) := 1-u+u^2/2-exp (-u)
  have hg : Continuous g := by unfold g;fun_prop
  have hgd : Differentiable ℝ g := by unfold g;fun_prop
  have hd (u : ℝ) : deriv g u=u-1+exp (-u) := by
    have hE := ((hasDerivAt_id u).neg).exp
    have hh := (((hasDerivAt_id u).const_sub 1).add
      (((hasDerivAt_id u).pow 2).div_const 2)).sub hE
    have hG : HasDerivAt g (u-1+exp (-u)) u := by
      convert hh using 1
      · funext w; unfold g; simp <;> ring
      · simp; ring
    exact hG.deriv
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hg.continuousOn hgd.differentiableOn
    (fun u hu=>by
      rw [hd]
      linarith [Real.add_one_le_exp (-u)])
  have h := hmono (show (0:ℝ)∈Ici 0 by simp) (show x∈Ici 0 from hx) hx
  unfold g at h
  simp at h
  linarith

/-- Exact opening integrals, with no issue at the threshold endpoint
since ordinary one-dimensional Lebesgue measure has null singletons. -/
theorem opening_below_exact {E : ℝ→ℝ} {a0 L f : ℝ}
    (ha0 : 0<a0) (hL : a0≤L)
    (hbelow : ∀ a∈Ioo a0 L,E a=1) :
    (∫ a in a0..L,E a-f/a)=L-a0-f*log (L/a0) := by
  have hL0 := ha0.trans_le hL
  have he : (∫ a in a0..L,E a-f/a)=(∫ a in a0..L,1-f/a) :=
    intervalIntegral.integral_congr_Ioo_of_le hL fun a ha=>by rw [hbelow a ha]
  rw [he]
  have hi : IntervalIntegrable (fun a : ℝ=>f/a) volume a0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL]
    exact continuousOn_const.div continuousOn_id (fun a ha=> (ha0.trans_le ha.1).ne')
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const]
  have hf : (∫ a in a0..L,f/a)=f*log (L/a0) := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha0 hL0]
    simp only [div_eq_mul_inv]
  rw [hf]
  simp

/-- Actual integral of inverse-square along a positive opening
interval. -/
theorem inverseSquare_integral {L B : ℝ} (hL : 0<L) (hB : L≤B) :
    (∫ a in L..B,(a^2)⁻¹)=L⁻¹-B⁻¹ := by
  have hB0 := hL.trans_le hB
  have hR : (∫ a in L..B,a^(-2:ℝ))=L⁻¹-B⁻¹ := by
    rw [integral_rpow (r:=(-2:ℝ)) (Or.inr ⟨by norm_num,?_⟩)]
    · norm_num
      simp [Real.rpow_neg,Real.rpow_one,hL.le,hB0.le]
      ring
    · rw [uIcc_of_le hB]
      intro hzero
      exact (not_le_of_gt hL) hzero.1
  refine (intervalIntegral.integral_congr_Ioo_of_le hB ?_).trans hR
  intro a ha
  change (a^2)⁻¹=a^(-2:ℝ)
  rw [Real.rpow_neg (hL.trans ha.1).le]
  norm_num

/-- The precise source-subtracted opening integral, with the
quadratic tail paid using f≤(n+1)L. -/
theorem opening_pointwise_lower {E : ℝ→ℝ} {a0 L B f N : ℝ}
    (ha0 : 1≤a0) (hL : a0≤L) (hB : L≤B)
    (hf : 0≤f) (hN : 0≤N) (hcap : f≤N*L)
    (hbelow : ∀ a∈Ioo a0 L,E a=1)
    (habove : ∀ a∈Ioo L B,1-exp (-f/a)≤E a)
    (hInt : IntervalIntegrable (fun a=>E a-f/a) volume a0 B) :
    L-f*log L-a0-N*f/2≤∫ a in a0..B,E a-f/a := by
  have ha00 := zero_lt_one.trans_le ha0
  have hL0 := ha00.trans_le hL
  have hB0 := hL0.trans_le hB
  have hbelow' := opening_below_exact ha00 hL hbelow (f:=f)
  have htail : -(f^2/(2*L))≤∫ a in L..B,E a-f/a := by
    have hInt' : IntervalIntegrable (fun a : ℝ=>-(f^2/2)*(a^2)⁻¹) volume L B := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hB]
      exact continuousOn_const.mul ((continuous_id.pow 2).continuousOn.inv₀
        (fun a ha=>pow_ne_zero _ (hL0.trans_le ha.1).ne'))
    have hInt2 : IntervalIntegrable (fun a=>E a-f/a) volume L B :=
      hInt.mono_set (by simpa only [uIcc_of_le hB,uIcc_of_le (hL.trans hB)] using Icc_subset_Icc_left hL)
    have hh : (∫ a in L..B,-(f^2/2)*(a^2)⁻¹)≤∫ a in L..B,E a-f/a := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hB hInt' hInt2
      intro a ha
      have ha0 := hL0.trans ha.1
      have hExp := exp_neg_quadratic (div_nonneg hf ha0.le)
      have heq : -(f^2/2)*(a^2)⁻¹=-(f/a)^2/2 := by field_simp [ha0.ne'] <;> ring
      rw [heq]
      have hA := habove a ha
      rw [neg_div] at hA
      linarith only [hA,hExp]
    rw [intervalIntegral.integral_const_mul,inverseSquare_integral hL0 hB] at hh
    refine le_trans ?_ hh
    have hm : 0≤(f^2/2)*B⁻¹ := by positivity
    have he : -(f^2/(2*L))=-(f^2/2)*L⁻¹ := by ring
    rw [he]
    nlinarith only [hm]
  have hsplit : (∫ a in a0..L,E a-f/a)+(∫ a in L..B,E a-f/a)=
      ∫ a in a0..B,E a-f/a := by
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact hInt.mono_set (by simp only [uIcc_of_le hL,uIcc_of_le (hL.trans hB)]; exact Icc_subset_Icc_right hB)
    · exact hInt.mono_set (by simp only [uIcc_of_le hB,uIcc_of_le (hL.trans hB)]; exact Icc_subset_Icc_left hL)
  rw [←hsplit,hbelow']
  have hf2 : f^2/(2*L)≤N*f/2 := by
    apply (div_le_iff₀ (by positivity : 0<2*L)).mpr
    have hh := mul_le_mul_of_nonneg_left hcap hf
    nlinarith
  have hlog := Real.log_div hL0.ne' ha00.ne'
  have hl : 0≤f*log a0 := mul_nonneg hf (Real.log_nonneg ha0)
  rw [hlog]
  nlinarith only [htail,hf2,hl]

section Jensen
variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- Actual concave Jensen inequality for a positive quotient,
in the probability normalization needed by the contact entropy
step. -/
theorem contact_log_jensen {g : X→ℝ} (hg : ∀ᵐ x ∂ν,0<g x)
    (hi : Integrable g ν) (hlog : Integrable (fun x=>log (g x)) ν) :
    (∫ x,log (g x) ∂ν)≤log (∫ x,g x ∂ν) := by
  let m := ∫ x,g x ∂ν
  have hgn : 0≤ᵐ[ν] g := hg.mono (fun _ h=>h.le)
  have hm : 0<m := by
    by_contra! hbad
    have he : m=0 := le_antisymm hbad (integral_nonneg_of_ae hgn)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hgn hi).mp he
    obtain ⟨x,hx,hx0⟩ := (hg.and hz).exists
    exact hx.ne' hx0
  have hpoint : ∀ᵐ x ∂ν,log (g x)≤log m+g x/m-1 := by
    filter_upwards [hg] with x hx
    have hh := Real.log_le_sub_one_of_pos (div_pos hx hm)
    rw [Real.log_div hx.ne' hm.ne'] at hh
    linarith
  have hlin : Integrable (fun x=>log m+g x/m-1) ν :=
    ((integrable_const (log m)).add (hi.div_const m)).sub (integrable_const 1)
  refine (integral_mono_ae hlog hlin hpoint).trans_eq ?_
  calc
    _=(∫ x,log m+g x/m ∂ν)-(∫ _ : X,(1:ℝ) ∂ν) := by
      simpa only [Pi.add_apply] using integral_sub
        ((integrable_const (log m)).add (hi.div_const m)) (integrable_const 1)
    _=((∫ _ : X,log m ∂ν)+(∫ x,g x/m ∂ν))-(∫ _ : X,(1:ℝ) ∂ν) := by
      rw [integral_add (integrable_const (log m)) (hi.div_const m)]
    _=log (∫ x,g x ∂ν) := by
      rw [MeasureTheory.integral_div,MeasureTheory.integral_const,MeasureTheory.integral_const]
      simp [m,hm.ne']

end Jensen
end Caloric.Actual
