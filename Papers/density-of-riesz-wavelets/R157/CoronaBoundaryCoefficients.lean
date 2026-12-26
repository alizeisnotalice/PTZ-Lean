import R157.LpInsert
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.CircleAverage
namespace R157
open Set Filter Function Complex MeasureTheory
open scoped Topology ENNReal lp InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

abbrev CoronaCircle:=AddCircle (2*Real.pi)
local instance coronaPeriodPositive:Fact (0<(2*Real.pi)):=⟨by positivity⟩
abbrev CoronaL2:=Lp ℂ 2 (@AddCircle.haarAddCircle (2*Real.pi) coronaPeriodPositive)
abbrev CoronaFourierSeq:=ℓ²(ℤ,ℂ)
abbrev CoronaHardySeq:=ℓ²(ℕ,ℂ)

def coronaFourierBasis:HilbertBasis ℤ ℂ CoronaL2:=fourierBasis

def coronaPositiveIndex:ℕ↪ℤ where
  toFun n:=n
  inj':=fun n m h=>by
    have H:(n:ℤ)=(m:ℤ):=h
    exact_mod_cast H

def coronaNegativeIndex:ℕ↪ℤ where
  toFun n:=-((n:ℤ)+1)
  inj':=fun n m h=>by
    have H:((n:ℤ)+1)=((m:ℤ)+1):=neg_injective h
    omega
lemma coronaNegativeIndex_apply (n:ℕ):coronaNegativeIndex n=-((n:ℤ)+1):=rfl
lemma coronaPositiveIndex_apply (n:ℕ):coronaPositiveIndex n=(n:ℤ):=rfl
lemma coronaIndex_partition (j:ℤ):j∈range coronaPositiveIndex ∨ j∈range coronaNegativeIndex:=by
  by_cases h:0 ≤ j
  · left;exact ⟨j.toNat,Int.toNat_of_nonneg h⟩
  · right
    let n:=(-j-1).toNat
    refine ⟨n,?_⟩
    change -((n:ℤ)+1)=j
    have H:0 ≤ -j-1:=by omega
    rw [show (n:ℤ)=-j-1 from Int.toNat_of_nonneg H]
    ring

def coronaNegativeBoundary (b:CoronaHardySeq):CoronaL2:=
  coronaFourierBasis.repr.symm (lpInsert coronaNegativeIndex b)
def coronaPositiveBoundary (b:CoronaHardySeq):CoronaL2:=
  coronaFourierBasis.repr.symm (lpInsert coronaPositiveIndex b)
lemma coronaNegativeBoundary_norm (b:CoronaHardySeq):‖coronaNegativeBoundary b‖=‖b‖:=by
  unfold coronaNegativeBoundary
  rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]
lemma coronaPositiveBoundary_norm (b:CoronaHardySeq):‖coronaPositiveBoundary b‖=‖b‖:=by
  unfold coronaPositiveBoundary
  rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]
lemma coronaNegativeBoundary_coefficient (b:CoronaHardySeq)(n:ℕ):
    fourierCoeff (coronaNegativeBoundary b) (coronaNegativeIndex n)=b n:=by
  rw [←fourierBasis_repr]
  change coronaFourierBasis.repr (coronaFourierBasis.repr.symm (lpInsert coronaNegativeIndex b)) _=_
  rw [LinearIsometryEquiv.apply_symm_apply,lpInsert_at]
lemma coronaNegativeBoundary_opposite (b:CoronaHardySeq):
    coronaNegativeBoundary (-b)=-coronaNegativeBoundary b:=by
  unfold coronaNegativeBoundary
  rw [map_neg,map_neg]

/-- Genuine Fourier support extraction from all negative coefficients
vanishing; no formal Hardy boundary theorem is assumed. -/
theorem coronaPositiveBoundary_of_negative_zero (g:CoronaL2)
    (hg:∀n:ℕ,fourierCoeff g (coronaNegativeIndex n)=0):
    ∃b:CoronaHardySeq,coronaPositiveBoundary b=g ∧ ‖b‖=‖g‖:=by
  let a:=coronaFourierBasis.repr g
  let b:=lpRestrict coronaPositiveIndex a
  have hEq:lpInsert coronaPositiveIndex b=a:=by
    apply lp.ext;funext j
    rcases coronaIndex_partition j with ⟨n,rfl⟩|⟨n,rfl⟩
    · rw [lpInsert_at,lpRestrict_apply]
    · have hOut:coronaNegativeIndex n∉range coronaPositiveIndex:=by
        rintro ⟨k,hk⟩
        change (k:ℤ)=-((n:ℤ)+1) at hk
        omega
      rw [lpInsert_zero _ _ hOut]
      change 0=coronaFourierBasis.repr g (coronaNegativeIndex n)
      rw [show coronaFourierBasis.repr g (coronaNegativeIndex n)=
        fourierCoeff g (coronaNegativeIndex n) from fourierBasis_repr _ _,hg]
  have hB:coronaPositiveBoundary b=g:=by
    unfold coronaPositiveBoundary
    rw [hEq,LinearIsometryEquiv.symm_apply_apply]
  exact ⟨b,hB,(coronaPositiveBoundary_norm b).symm.trans (congrArg norm hB)⟩

/-- An actual finitely supported bilinear ℓ² dual bound gives the
genuine ℓ² coefficients. No Hahn--Banach/Riesz extension is needed:
test the conjugate coefficients on each finite index set. -/
theorem coronaFiniteDualToLp (b:ℕ→ℂ)(C:ℝ)(hC:0 ≤ C)
    (h:∀s:Finset ℕ,∀c:ℕ→ℂ,‖∑n∈s,c n*b n‖ ≤ C*Real.sqrt (∑n∈s,‖c n‖^2)):
    ∃B:CoronaHardySeq,(∀n,B n=b n) ∧ ‖B‖ ≤ C:=by
  have hF:∀s:Finset ℕ,∑n∈s,‖b n‖^2 ≤ C^2:=by
    intro s
    let F:ℝ:=∑n∈s,‖b n‖^2
    have hF0:0 ≤ F:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have hH:=h s (fun n=>conj (b n))
    have hEq:(∑n∈s,conj (b n)*b n)=((F:ℝ):ℂ):=by
      simp only [Complex.conj_mul']
      unfold F
      push_cast
      rfl
    rw [hEq,Complex.norm_real,Real.norm_of_nonneg hF0] at hH
    simp only [Complex.norm_conj] at hH
    change F ≤ C*Real.sqrt F at hH
    have hs:=Real.sq_sqrt hF0
    have hS0:=Real.sqrt_nonneg F
    have hSL:Real.sqrt F ≤ C:=by
      by_contra! H
      have hp:=mul_pos (sub_pos.mpr H) (lt_of_le_of_lt hC H)
      nlinarith
    exact le_trans (le_of_eq hs.symm) (pow_le_pow_left₀ hS0 hSL 2)
  have hMem:Memℓp b 2:=memℓp_gen' (C:=C^2) (fun s=>by
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using hF s)
  let B:CoronaHardySeq:=⟨b,hMem⟩
  refine ⟨B,fun _=>rfl,?_⟩
  have hS:Summable (fun n=>‖b n‖^2):=by
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp B).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hT:(∑'n,‖b n‖^2) ≤ C^2:=le_of_tendsto' hS.hasSum (fun s=>hF s)
  apply (sq_le_sq₀ (norm_nonneg _) hC).1
  rw [lp_square_norm]
  exact hT
end
end R157
