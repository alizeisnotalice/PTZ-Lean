import R157.RealReferenceChart
import R157.LpChannelPack
namespace R157
open Set Filter Function MeasureTheory Complex
open scoped Topology ENNReal lp ComplexConjugate
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}{I:Type*}[DecidableEq I]

def conjugateLpCoefficients (a:ℓ²(I,ℂ)):ℓ²(I,ℂ):=
  ⟨fun i=>conj (a i),by
    have hS:Summable (fun i:I=>‖a i‖^2):=lp_scalar_square_summable a
    exact memℓp_gen (by simpa [Complex.norm_conj,ENNReal.toReal_natCast,Real.rpow_natCast] using hS)⟩

lemma conjugateLpCoefficients_apply (a:ℓ²(I,ℂ))(i:I):
    conjugateLpCoefficients a i=conj (a i):=rfl
lemma conjugateLpCoefficients_eq_iff (a:ℓ²(I,ℂ)):
    conjugateLpCoefficients a=a↔∀i,conj (a i)=a i:=by
  constructor
  · intro h i
    exact congrArg (fun a:ℓ²(I,ℂ)=>a i) h
  · intro h
    apply lp.ext
    funext i
    exact h i

/-- Actual conjugation commute for any bounded complex physical synthesis
with real singleton atoms, from the complete Hilbert ℓ² expansion. -/
theorem actual_real_synthesis_commutes (S:ℓ²(I,ℂ)→L[ℂ]FreqL2 (d+1))
    (hS:∀i:I,realLp (S (lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ))))(a:ℓ²(I,ℂ)):
    conjugationLp (S a)=S (conjugateLpCoefficients a):=by
  classical
  let L:ℓ²(I,ℂ)→L[ℝ]FreqL2 (d+1):=conjugationLp.comp (S.restrictScalars ℝ)
  have hLeft:HasSum (fun i=>L (lp.single (E:=fun _ : I=>ℂ) 2 i (a i))) (L a):=
    (lp.hasSum_single (by norm_num:(2:ℝ≥0∞) ≠ ⊤) a).mapL L
  have hRight:HasSum (fun i=>S (lp.single (E:=fun _ : I=>ℂ) 2 i ((conjugateLpCoefficients a) i)))
      (S (conjugateLpCoefficients a)):=
    (lp.hasSum_single (by norm_num:(2:ℝ≥0∞) ≠ ⊤) (conjugateLpCoefficients a)).mapL S
  have hSummand:∀i:I,L (lp.single (E:=fun _ : I=>ℂ) 2 i (a i))=S (lp.single (E:=fun _ : I=>ℂ) 2 i ((conjugateLpCoefficients a) i)):=by
    intro i
    have h1:lp.single (E:=fun _ : I=>ℂ) 2 i (a i)=(a i)•lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ):=by
      rw [←lp.single_smul,smul_eq_mul,mul_one]
    have h2:lp.single (E:=fun _ : I=>ℂ) 2 i ((conjugateLpCoefficients a) i)=
      (conj (a i))•lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ):=by
      rw [conjugateLpCoefficients_apply,←lp.single_smul,smul_eq_mul,mul_one]
    rw [h1,h2]
    change conjugationLp (S ((a i)•lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ)))=_
    rw [map_smul,conjugationLp_complex_smul,show conjugationLp (S (lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ)))=
      S (lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ)) from hS i,map_smul]
  exact hLeft.unique (hRight.congr_fun hSummand)

def realCoeffSubspace (I:Type*):Submodule ℝ (ℓ²(I,ℂ)) where
  carrier:={a|∀i,conj (a i)=a i}
  zero_mem':=by simp
  add_mem':=by
    intro a b ha hb i
    change conj (a i+b i)=a i+b i
    rw [map_add,ha i,hb i]
  smul_mem':=by
    intro c a ha i
    change conj ((c:ℂ)*a i)=(c:ℂ)*a i
    rw [map_mul,Complex.conj_ofReal,ha i]

def realPhysicalSubspace (d:ℕ):Submodule ℝ (FreqL2 (d+1)):=
  ((@conjugationLp d)-ContinuousLinearMap.id ℝ (FreqL2 (d+1))).ker
lemma realPhysicalSubspace_mem (f:FreqL2 (d+1)):
    f∈realPhysicalSubspace d↔realLp f:=by
  change ((@conjugationLp d)-ContinuousLinearMap.id ℝ (FreqL2 (d+1))) f=0↔conjugationLp f=f
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,sub_eq_zero]

lemma actual_real_Riesz_iff_real_coefficients
    (U:ℓ²(I,ℂ)≃L[ℂ]FreqL2 (d+1))(hU:∀i:I,realLp (U (lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ))))
    (a:ℓ²(I,ℂ)):
    U a∈realPhysicalSubspace d↔a∈realCoeffSubspace I:=by
  rw [realPhysicalSubspace_mem]
  change conjugationLp (U a)=U a↔∀i,conj (a i)=a i
  rw [show conjugationLp (U a)=U (conjugateLpCoefficients a) from
    actual_real_synthesis_commutes (U:ℓ²(I,ℂ)→L[ℂ]FreqL2 (d+1)) hU a]
  exact U.injective.eq_iff.trans (conjugateLpCoefficients_eq_iff a)

/-- Actual restriction of complex Riesz synthesis to the real
coefficient and real-valued physical Hilbert subspaces. The inverse
is the restriction of the genuine complex inverse, not just an
assumed realification fact. -/
def actual_real_Riesz_restriction
    (U:ℓ²(I,ℂ)≃L[ℂ]FreqL2 (d+1))(hU:∀i:I,realLp (U (lp.single (E:=fun _ : I=>ℂ) 2 i (1:ℂ)))):
    realCoeffSubspace I≃L[ℝ]realPhysicalSubspace d where
  toFun a:=⟨U a.1,(actual_real_Riesz_iff_real_coefficients U hU a.1).2 a.2⟩
  invFun y:=⟨U.symm y.1,(actual_real_Riesz_iff_real_coefficients U hU (U.symm y.1)).1
    (by rw [U.apply_symm_apply];exact y.2)⟩
  left_inv a:=Subtype.ext (U.symm_apply_apply a.1)
  right_inv y:=Subtype.ext (U.apply_symm_apply y.1)
  map_add' a b:=Subtype.ext (U.map_add a.1 b.1)
  map_smul' c a:=Subtype.ext ((U.toLinearEquiv.restrictScalars ℝ).map_smul c a.1)
  continuous_toFun:=(U.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=(U.symm.continuous.comp continuous_subtype_val).subtype_mk _
end
end R157
