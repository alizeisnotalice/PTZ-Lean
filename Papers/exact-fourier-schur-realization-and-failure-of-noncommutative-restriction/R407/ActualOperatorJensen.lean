import R407.ActualTraceSemifinite
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace R407
open Filter MeasureTheory Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- Explicit supporting affine line at any real m for |t|^p, p≥1.
Young's inequality gives the p>1 case including nonintegral powers. -/
lemma abs_rpow_affine_support {p:ℝ}(hp:1≤p)(m:ℝ):
    ∃a b:ℝ,a*m+b=|m|^p ∧ ∀t:ℝ,a*t+b≤|t|^p := by
  by_cases hp1 : p = 1
  · rw [hp1]
    by_cases hn : 0 ≤ m
    · exact ⟨1,0,by simp [abs_of_nonneg hn],fun t=>by simpa using le_abs_self t⟩
    · exact ⟨-1,0,by simp [abs_of_neg (lt_of_not_ge hn)],fun t=>by simpa using neg_le_abs t⟩
  have hp':1<p:=lt_of_le_of_ne hp (Ne.symm hp1)
  by_cases hm:m=0
  · refine ⟨0,0,?_,fun t=>?_⟩
    · simp [hm,Real.zero_rpow (by positivity: p≠0)]
    · simpa using Real.rpow_nonneg (abs_nonneg t) p
  let q:=p/(p-1)
  let c:ℝ:= if 0 ≤ m then Real.rpow |m| (p-1) else -(Real.rpow |m| (p-1))
  have hconj:p.HolderConjugate q:=(Real.holderConjugate_iff_eq_conjExponent hp').mpr rfl
  have hcp:|c|=|m|^(p-1) := by
    unfold c
    split <;> change |(_ : ℝ)| = _ <;> simp [Real.rpow_nonneg (abs_nonneg m) (p-1)]
  have hcm:c*m=|m|^p := by
    unfold c
    have hmpos : 0 < |m| := abs_pos.mpr hm
    have he : |m|^(p-1)*|m| = |m|^p := by
      calc
        |m|^(p-1)*|m| = |m|^(p-1)*|m|^(1:ℝ) := by rw [Real.rpow_one]
        _ = |m|^((p-1)+1) := (Real.rpow_add hmpos _ _).symm
        _ = |m|^p := by ring_nf
    split
    · rename_i hh
      simpa only [abs_of_nonneg hh] using he
    · rename_i hh
      rw [neg_mul_comm,←abs_of_neg (lt_of_not_ge hh)]
      exact he
  have hpow : |c|^q = |m|^p := by
    rw [hcp,←Real.rpow_mul (abs_nonneg m)]
    have he:(p-1)*q=p:=by unfold q; have h : p-1≠0 := sub_ne_zero.mpr (ne_of_gt hp'); field_simp
    rw [he]
  refine ⟨p*c,-(p-1)*|m|^p,?_,fun t=>?_⟩
  · rw [mul_assoc,hcm];ring
  · have hh:=Real.young_inequality t c hconj
    rw [hpow] at hh
    have hq:0<q:=by unfold q; exact div_pos (zero_lt_one.trans hp') (sub_pos.mpr hp')
    have hr:0<p:=zero_lt_one.trans_le hp
    have hs:(p/q)=(p-1):=by unfold q; have h : p-1≠0 := sub_ne_zero.mpr (ne_of_gt hp'); field_simp
    have hh' : p*(t*c) ≤ p*(|t|^p/p+|m|^p/q):=mul_le_mul_of_nonneg_left hh hr.le
    have h1:p*(|t|^p/p+|m|^p/q)=|t|^p+(p-1)*|m|^p:=by
      rw [mul_add,show p*(|t|^p/p)=|t|^p by field_simp]
      rw [show p*(|m|^p/q)=p/q*|m|^p by ring,hs]
    rw [h1] at hh'
    linarith [show p*c*t=p*(t*c) by ring]

section Hilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar Jensen for the genuine vector state of any bounded selfadjoint
operator. No spectral measure model assumed: affine support + actual CFC
order suffice. -/
theorem actual_vector_Jensen (T:HOp H) (hT:IsSelfAdjoint T) (v:H) (hv:‖v‖=1)
    {p:ℝ}(hp:1≤p) :
    |Complex.re ⟪v,T v⟫_ℂ|^p≤Complex.re ⟪v,cfc (fun t:ℝ=>|t|^p) T v⟫_ℂ := by
  let m:=Complex.re ⟪v,T v⟫_ℂ
  obtain ⟨a,b,hEq,hle⟩:=abs_rpow_affine_support hp m
  have hAff:Continuous (fun t:ℝ=>a*t+b):=by fun_prop
  have hAbs:Continuous (fun t:ℝ=>|t|^p):=(Real.continuous_rpow_const (zero_le_one.trans hp)).comp continuous_abs
  have hCfcLe:cfc (fun t:ℝ=>a*t+b) T≤cfc (fun t:ℝ=>|t|^p) T :=
    (cfc_le_iff _ _ T hAff.continuousOn hAbs.continuousOn hT).mpr (fun t _=>hle t)
  have hCfcAff:cfc (fun t:ℝ=>a*t+b) T=(a:ℂ) • T+(b:ℂ) • (1:HOp H) := by
    rw [cfc_add_const b (fun t:ℝ=>a*t) T, cfc_const_mul_id a T hT]
    rfl
  rw [hCfcAff,ContinuousLinearMap.le_def,←ContinuousLinearMap.nonneg_iff_isPositive] at hCfcLe
  have hPos:=actual_positive_quad _ hCfcLe v
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    inner_smul_right,inner_smul_right,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hPos
  have hv2:Complex.re ⟪v,v⟫_ℂ=1:=by rw [show Complex.re ⟪v,v⟫_ℂ=‖v‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) v,hv,one_pow]
  rw [hv2,mul_one] at hPos
  change |m|^p≤_
  exact hEq ▸ sub_nonneg.mp hPos
end Hilbert

end
end R407
