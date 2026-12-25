import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Actual independent uniform signs on every finite index family. -/
namespace R466
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000

abbrev SignFamily (ι:Type*) := ι→Bool

def signValue {ι:Type*} (ε:SignFamily ι) (i:ι) : ℝ :=
  if ε i then 1 else -1

def signAverage {ι:Type*} [Fintype ι] (f:SignFamily ι→ℝ) : ℝ :=
  (∑ ε:SignFamily ι,f ε)/(Fintype.card (SignFamily ι):ℝ)

theorem sign_card_pos {ι:Type*} [Fintype ι] : 0<Fintype.card (SignFamily ι):=Fintype.card_pos_iff.mpr ⟨fun _=>true⟩

theorem signValue_sq {ι:Type*} (ε:SignFamily ι) (i:ι) :
    (signValue ε i)^2=1 := by unfold signValue;split <;> norm_num

def flipSign {ι:Type*} [DecidableEq ι] (i:ι) : SignFamily ι≃SignFamily ι where
  toFun ε j := if j=i then !ε j else ε j
  invFun ε j := if j=i then !ε j else ε j
  left_inv ε := by funext j;by_cases h:j=i<;>simp [h]
  right_inv ε := by funext j;by_cases h:j=i<;>simp [h]

theorem signValue_flip_self {ι:Type*} [DecidableEq ι] (i:ι) (ε:SignFamily ι) :
    signValue (flipSign i ε) i= -signValue ε i := by
  cases h:ε i <;> simp [signValue,flipSign,h]

theorem signValue_flip_other {ι:Type*} [DecidableEq ι] {i j:ι} (h:j≠i) (ε:SignFamily ι) :
    signValue (flipSign i ε) j=signValue ε j := by simp [signValue,flipSign,h]

theorem signAverage_covariance {ι:Type*} [Fintype ι] (i j:ι) :
    signAverage (fun ε=>signValue ε i*signValue ε j)=if i=j then 1 else 0 := by
  classical
  have hN:(Fintype.card (SignFamily ι):ℝ)≠0:=by exact_mod_cast (sign_card_pos (ι:=ι)).ne'
  by_cases he:i=j
  · subst j
    rw [if_pos rfl]
    unfold signAverage
    have h:∀ ε:SignFamily ι,signValue ε i*signValue ε i=1:=by intro ε;rw [←pow_two,signValue_sq]
    simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,div_self hN]
  · rw [if_neg he]
    unfold signAverage
    have hs:∑ ε:SignFamily ι,signValue ε i*signValue ε j= -(∑ ε:SignFamily ι,signValue ε i*signValue ε j) := by
      calc
        _=∑ ε:SignFamily ι,signValue (flipSign i ε) i*signValue (flipSign i ε) j:=
          (Equiv.sum_comp (flipSign i) (fun ε=>signValue ε i*signValue ε j)).symm
        _=_:=by simp only [signValue_flip_self,signValue_flip_other (Ne.symm he),neg_mul,Finset.sum_neg_distrib]
    have h:∑ ε:SignFamily ι,signValue ε i*signValue ε j=0:=by linarith
    rw [h,zero_div]

theorem signAverage_add {ι:Type*} [Fintype ι] (f g:SignFamily ι→ℝ) :
    signAverage (fun ε=>f ε+g ε)=signAverage f+signAverage g := by
  simp only [signAverage,Finset.sum_add_distrib,add_div]

theorem signAverage_mul_const {ι:Type*} [Fintype ι] (f:SignFamily ι→ℝ) (a:ℝ) :
    signAverage (fun ε=>f ε*a)=signAverage f*a := by
  simp only [signAverage,←Finset.sum_mul]
  ring

theorem signAverage_sum {ι κ:Type*} [Fintype ι] [Fintype κ] (f:κ→SignFamily ι→ℝ) :
    signAverage (fun ε=>∑ j:κ,f j ε)=∑ j:κ,signAverage (f j) := by
  unfold signAverage
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem signAverage_real_square {ι:Type*} [Fintype ι] (v:ι→ℝ):
    signAverage (fun ε=>(∑ i:ι,signValue ε i*v i)^2)=∑ i:ι,(v i)^2 := by
  classical
  calc
    _=signAverage (fun ε=>∑ i:ι,∑ j:ι,(signValue ε i*signValue ε j)*(v i*v j)):=by
      congr 1
      funext ε
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=∑ i:ι,∑ j:ι,signAverage (fun ε=>(signValue ε i*signValue ε j)*(v i*v j)):=by
      rw [signAverage_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact signAverage_sum _
    _=∑ i:ι,(v i)^2:=by
      apply Finset.sum_congr rfl
      intro i _
      simp only [signAverage_mul_const,signAverage_covariance]
      rw [Finset.sum_eq_single i]
      · simp [pow_two]
      · intro j hj hji;simp [Ne.symm hji]
      · simp

def signedSynthesis {ι:Type*} [Fintype ι] (v:ι→ℂ) (ε:SignFamily ι):ℂ :=
  ∑ i:ι,(signValue ε i:ℂ)*v i

theorem complex_norm_sq (z:ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem signAverage_complex_square {ι:Type*} [Fintype ι] (v:ι→ℂ):
    signAverage (fun ε=>‖signedSynthesis v ε‖^2)=∑ i:ι,‖v i‖^2 := by
  have h : ∀ ε:SignFamily ι,‖signedSynthesis v ε‖^2=
        (∑ i:ι,signValue ε i*(v i).re)^2+(∑ i:ι,signValue ε i*(v i).im)^2 := by
    intro ε
    rw [complex_norm_sq]
    simp [signedSynthesis,Complex.mul_re,Complex.mul_im]
  simp only [h,signAverage_add,signAverage_real_square,complex_norm_sq,Finset.sum_add_distrib]

theorem signAverage_concave {ι:Type*} [Fintype ι] (f:SignFamily ι→ℝ) (hf:∀ ε,0≤f ε)
    {r:ℝ} (hr:0≤r) (hr':r≤1) :
    signAverage (fun ε=>f ε^r)≤(signAverage f)^r := by
  classical
  let N:ℝ:=Fintype.card (SignFamily ι)
  have hN:0<N:=by dsimp [N]; exact_mod_cast sign_card_pos (ι:=ι)
  have h := (Real.concaveOn_rpow hr hr').le_map_sum (t:=Finset.univ)
    (w:=fun _ : SignFamily ι=>N⁻¹) (p:=f)
    (fun _ _=>inv_nonneg.mpr hN.le)
    (by simp [N,nsmul_eq_mul,hN.ne'])
    (fun ε _=>hf ε)
  simp only [smul_eq_mul,←Finset.mul_sum] at h
  simpa only [signAverage,div_eq_mul_inv,mul_comm] using h

theorem signAverage_subquadratic {ι:Type*} [Fintype ι] (v:ι→ℂ)
    {q:ℝ} (hq:0<q) (hq2:q≤2) :
    signAverage (fun ε=>‖signedSynthesis v ε‖^q) ≤ (∑ i:ι,‖v i‖^2)^(q/2) := by
  have h:=signAverage_concave (fun ε=>‖signedSynthesis v ε‖^2)
    (fun _=>sq_nonneg _) (show 0≤q/2 by positivity) (show q/2≤1 by linarith)
  rw [signAverage_complex_square] at h
  have he:∀ ε:SignFamily ι,(‖signedSynthesis v ε‖^2)^(q/2)=‖signedSynthesis v ε‖^q:=by
    intro ε
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  simpa only [he] using h

end
end R466
