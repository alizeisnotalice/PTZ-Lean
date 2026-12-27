import Caloric.ActualContactLossBound

/-! Exact entropy/Jensen receiver on the actual weighted graph.
Direct tangent inequality is multiplied by ψ f before integration;
this handles f=0 without a separately assumed logarithmic
integrability of L/f. The leading entropy coefficient remains one.
Draft. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal
namespace Caloric.Actual
open Set Real MeasureTheory Filter Metric Function

theorem log_div_tangent {Y M L f : ℝ} (hY : 0<Y) (hM : 0<M)
    (hL : 0<L) (hf : 0≤f) :
    f*log L≤f*log f+f*log (Y/M)+(M/Y)*L-f := by
  rcases eq_or_lt_of_le hf with he|hp
  · rw [←he]
    simp
    positivity
  · have hpos : 0<(L/f)/(Y/M) := div_pos (div_pos hL hp) (div_pos hY hM)
    have h0 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (div_pos hL hp).ne' (div_pos hY hM).ne',
      Real.log_div hL.ne' hp.ne'] at h0
    have hh := mul_le_mul_of_nonneg_left h0 hp.le
    have heq : f*((L/f)/(Y/M)-1)=M/Y*L-f := by
      field_simp [hY.ne',hM.ne',hp.ne'] <;> ring
    rw [heq] at hh
    nlinarith only [hh]

theorem log_le_half {x : ℝ} (hx : 0<x) : log x≤x/2 := by
  have h := Real.log_le_sub_one_of_pos (show 0<x/2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num : (2:ℝ)≠0)] at h
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

section Entropy

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

theorem weighted_opening_entropy {ψ f L : X→ℝ}
    (hψ : ∀ᵐ z ∂ν,0≤ψ z) (hf : ∀ᵐ z ∂ν,0≤f z) (hL : ∀ᵐ z ∂ν,0<L z)
    (hiM : Integrable (fun z=>ψ z*f z) ν)
    (hiY : Integrable (fun z=>ψ z*L z) ν)
    (hiH : Integrable (fun z=>ψ z*f z*log (f z)) ν)
    (hiFL : Integrable (fun z=>ψ z*f z*log (L z)) ν)
    (hM : 0<∫ z,ψ z*f z ∂ν) (hY : 0<∫ z,ψ z*L z ∂ν) :
    (∫ z,ψ z*f z*log (L z) ∂ν)≤
      (∫ z,ψ z*f z*log (f z) ∂ν)+
      (∫ z,ψ z*f z ∂ν)*log ((∫ z,ψ z*L z ∂ν)/(∫ z,ψ z*f z ∂ν)) := by
  let M := ∫ z,ψ z*f z ∂ν
  let Y := ∫ z,ψ z*L z ∂ν
  let H := ∫ z,ψ z*f z*log (f z) ∂ν
  have hPoint : ∀ᵐ z ∂ν,ψ z*f z*log (L z)≤
      ψ z*f z*log (f z)+(ψ z*f z)*log (Y/M)+(M/Y)*(ψ z*L z)-ψ z*f z := by
    filter_upwards [hψ,hf,hL] with z hp hfz hl
    have hh := mul_le_mul_of_nonneg_left (log_div_tangent hY hM hl hfz) hp
    nlinarith only [hh]
  have hI : Integrable (fun z=>ψ z*f z*log (f z)+(ψ z*f z)*log (Y/M)+
      (M/Y)*(ψ z*L z)-ψ z*f z) ν :=
    ((hiH.add (hiM.mul_const _)).add (hiY.const_mul _)).sub hiM
  have h := integral_mono_ae hiFL hI hPoint
  have hSub : (∫ z,ψ z*f z*log (f z)+(ψ z*f z)*log (Y/M)+
      (M/Y)*(ψ z*L z)-ψ z*f z ∂ν)=
      (∫ z,ψ z*f z*log (f z)+(ψ z*f z)*log (Y/M)+(M/Y)*(ψ z*L z) ∂ν)-M := by
    simpa only [Pi.add_apply] using integral_sub
      ((hiH.add (hiM.mul_const _)).add (hiY.const_mul _)) hiM
  have hAdd : (∫ z,ψ z*f z*log (f z)+(ψ z*f z)*log (Y/M)+(M/Y)*(ψ z*L z) ∂ν)=
      (∫ z,ψ z*f z*log (f z)+(ψ z*f z)*log (Y/M) ∂ν)+(M/Y)*Y := by
    have hEq := integral_add (hiH.add (hiM.mul_const (log (Y/M)))) (hiY.const_mul (M/Y))
    simp only [Pi.add_apply] at hEq
    rw [integral_const_mul] at hEq
    exact hEq
  rw [hSub,hAdd,integral_add hiH (hiM.mul_const _),integral_mul_const] at h
  change _≤H+M*log (Y/M)+(M/Y)*Y-M at h
  have hY' : 0<Y := hY
  have he : M/Y*Y=M := div_mul_cancel₀ _ hY'.ne'
  rw [he,add_sub_cancel_right] at h
  exact h

end Entropy

/-- Uniform logarithmic correction, assuming only the true entropy
upper rate and positive mass bounds supplied by Lemma 2. -/
theorem opening_entropy_log_budget {m K A : ℝ} (hm : 0<m)
    (hK : 0≤K) (hA : 0≤A) :
    ∃ C : ℝ,0≤C ∧ ∀ {M Y H ℓ : ℝ},
      m≤M→M≤1→0<Y→0≤ℓ→H≤A*(1+ℓ) →
      Y≤H+M*log (Y/M)+K→Y≤H+C*log (2+ℓ) := by
  let D := max m (2*(A+K+1))
  have hD : 0<D := hm.trans_le (le_max_left _ _)
  let c := K+log (D/m)
  have hc : 0≤c := add_nonneg hK (Real.log_nonneg ((le_div_iff₀ hm).2 (by
    change 1*m≤max m (2*(A+K+1));rw [one_mul];exact le_max_left _ _)))
  let C := c/log 2+1
  have hlog2 : 0<log 2 := Real.log_pos (by norm_num)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro M Y H ℓ hM hM1 hY hℓ hH hineq
  have hMpos := hm.trans_le hM
  have hYm := div_pos hY hMpos
  have hL := mul_le_mul_of_nonneg_left (log_le_half hYm) hMpos.le
  have he : M*((Y/M)/2)=Y/2 := by field_simp [hMpos.ne']
  rw [he] at hL
  have hY' : Y≤D*(2+ℓ) := by
    have hR : Y≤2*(H+K) := by linarith
    have hD' : 2*(A+K+1)≤D := le_max_right _ _
    have h := mul_le_mul_of_nonneg_right hD' (by linarith : 0≤2+ℓ)
    nlinarith [mul_nonneg hK hℓ,mul_nonneg hA hℓ]
  have hratio : Y/M≤(D/m)*(2+ℓ) := by
    calc
      _≤Y/m := div_le_div_of_nonneg_left hY.le hm hM
      _≤(D*(2+ℓ))/m := div_le_div_of_nonneg_right hY' hm.le
      _=_ := by ring
  have hlog : log (Y/M)≤log (D/m)+log (2+ℓ) := by
    refine (Real.log_le_log hYm hratio).trans_eq ?_
    exact Real.log_mul (div_pos hD hm).ne' (by linarith : (2+ℓ:ℝ)≠0)
  have hCoef : 0≤log (D/m)+log (2+ℓ) :=
    add_nonneg (Real.log_nonneg ((le_div_iff₀ hm).2 (by change 1*m≤max m (2*(A+K+1));rw [one_mul];exact le_max_left _ _)))
      (Real.log_nonneg (by linarith))
  have hh := (mul_le_mul_of_nonneg_left hlog hMpos.le).trans
    (mul_le_of_le_one_left hCoef hM1)
  have hTarget : Y≤H+c+log (2+ℓ) := by unfold c;linarith
  have hL2 : log 2≤log (2+ℓ) := Real.log_le_log (by norm_num) (by linarith)
  have hAbs := mul_le_mul_of_nonneg_left hL2 (div_nonneg hc hlog2.le)
  have heq : c/log 2*log 2=c := by field_simp [hlog2.ne']
  rw [heq] at hAbs
  unfold C
  nlinarith only [hTarget,hAbs]

end Caloric.Actual
