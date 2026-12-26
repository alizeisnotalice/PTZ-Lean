import R157.ActualPositiveDetailDensity
import R157.LpIndexEquiv
namespace R157
open Set Filter MeasureTheory
open scoped Topology lp ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {d m:ℕ}{A:Aut (d+1)}

def multiNegateIndex (d m:ℕ):MultiIndex d m≃MultiIndex d m where
  toFun v:=((v.1.1,-v.1.2),v.2)
  invFun v:=((v.1.1,-v.1.2),v.2)
  left_inv v:=by rcases v with ⟨⟨i,k⟩,α⟩;simp
  right_inv v:=by rcases v with ⟨⟨i,k⟩,α⟩;simp

def SourceRieszMultiwavelet (A:Aut (d+1))(g:Fin m→FreqL2 (d+1)):Prop:=
  ∃U:ℓ²(MultiIndex (d+1) m,ℂ)≃L[ℂ]FreqL2 (d+1),
    ∀v:MultiIndex (d+1) m,U (lp.single 2 v 1)=actualSpatialAffine A v.1.1 (-v.1.2) (g v.2)

theorem actual_multi_source_sign_equiv (A:Aut (d+1))(g:Fin m→FreqL2 (d+1)):
    SourceRieszMultiwavelet A g↔ActualRieszMultiwavelet A g:=by
  classical
  constructor <;> rintro ⟨U,hU⟩ <;>
    refine ⟨(lpReindex (multiNegateIndex (d+1) m)).toContinuousLinearEquiv.trans U,?_⟩ <;>
    intro v
  · change U (lpReindex (multiNegateIndex (d+1) m) (lp.single 2 v 1))=_
    rw [lpReindex_single,hU]
    rcases v with ⟨⟨i,k⟩,α⟩
    simp [multiNegateIndex]
  · change U (lpReindex (multiNegateIndex (d+1) m) (lp.single 2 v 1))=_
    rw [lpReindex_single,hU]
    rfl

structure SourceReferenceMultiwavelet (A:Aut (d+1))(m:ℕ) where
  psi:Fin m→FreqL2 (d+1)
  basis:HilbertBasis (MultiIndex (d+1) m) ℂ (FreqL2 (d+1))
  atom:∀v:MultiIndex (d+1) m,basis v=actualSpatialAffine A v.1.1 (-v.1.2) (psi v.2)

def sourcePositiveDetail (R:SourceReferenceMultiwavelet A m)(f:FreqL2 (d+1)):Prop:=
  ∀v:MultiIndex (d+1) m,v.1.1<0→R.basis.repr f v=0
def sourceFinitePositiveDetail (R:SourceReferenceMultiwavelet A m)(l:ℕ)(f:FreqL2 (d+1)):Prop:=
  ∀v:MultiIndex (d+1) m,¬(0≤v.1.1∧v.1.1≤(l:ℤ))→R.basis.repr f v=0

def plusReferenceFromSource (R:SourceReferenceMultiwavelet A m):ReferenceMultiwavelet A m where
  psi:=R.psi
  basis:=⟨R.basis.repr.trans (lpReindex (multiNegateIndex (d+1) m))⟩
  atom:=by
    classical
    intro v
    let b:HilbertBasis (MultiIndex (d+1) m) ℂ (FreqL2 (d+1)):=
      ⟨R.basis.repr.trans (lpReindex (multiNegateIndex (d+1) m))⟩
    change b v=_
    rw [←b.repr_symm_single]
    change R.basis.repr.symm ((lpReindex (multiNegateIndex (d+1) m)).symm (lp.single 2 v 1))=_
    have hE:(lpReindex (E:=ℂ) (multiNegateIndex (d+1) m)).symm=lpReindex (E:=ℂ) (multiNegateIndex (d+1) m):=by
      apply LinearIsometryEquiv.ext
      intro f
      apply lp.ext;funext u;rfl
    rw [hE,lpReindex_single,R.basis.repr_symm_single,R.atom]
    rcases v with ⟨⟨i,k⟩,β⟩
    simp [multiNegateIndex]

lemma source_plus_reference_repr (R:SourceReferenceMultiwavelet A m)(f:FreqL2 (d+1))
    (v:MultiIndex (d+1) m):
    (plusReferenceFromSource R).basis.repr f v=R.basis.repr f (multiNegateIndex (d+1) m v):=rfl
lemma source_positive_detail_equiv (R:SourceReferenceMultiwavelet A m)(f:FreqL2 (d+1)):
    sourcePositiveDetail R f↔PositiveDetail (plusReferenceFromSource R) f:=by
  constructor
  · intro H v hv
    rw [source_plus_reference_repr]
    exact H _ hv
  · intro H v hv
    have h:=H (multiNegateIndex (d+1) m v) hv
    rw [source_plus_reference_repr] at h
    rcases v with ⟨⟨i,k⟩,β⟩
    simpa [multiNegateIndex] using h
lemma source_finite_positive_detail_equiv (R:SourceReferenceMultiwavelet A m)(l:ℕ)(f:FreqL2 (d+1)):
    sourceFinitePositiveDetail R l f↔FinitePositiveDetail (plusReferenceFromSource R) l f:=by
  constructor
  · intro H v hv
    rw [source_plus_reference_repr]
    exact H _ hv
  · intro H v hv
    have h:=H (multiNegateIndex (d+1) m v) hv
    rw [source_plus_reference_repr] at h
    rcases v with ⟨⟨i,k⟩,β⟩
    simpa [multiNegateIndex] using h

/-- Literal Theorem5.1 in the original source translation convention,
including the exact same finite positive detail levels and all
dimensions and arbitrary finite generator tuples. -/
theorem actual_source_positive_detail_Riesz_dense (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A):
    (∀(f:Fin m→FreqL2 (d+1)),(∀β,sourcePositiveDetail R (f β))→∀ε:ℝ,0<ε→
      ∃g:Fin m→FreqL2 (d+1),SourceRieszMultiwavelet A g∧(∀β,sourcePositiveDetail R (g β))∧∀β,‖g β-f β‖<ε)∧
    (∀(l:ℕ)(f:Fin m→FreqL2 (d+1)),(∀β,sourceFinitePositiveDetail R l (f β))→∀ε:ℝ,0<ε→
      ∃g:Fin m→FreqL2 (d+1),SourceRieszMultiwavelet A g∧(∀β,sourceFinitePositiveDetail R l (g β))∧∀β,‖g β-f β‖<ε):=by
  constructor
  · intro f hf ε hε
    obtain ⟨g,hg,hDetail,hErr⟩:=actual_positive_detail_Riesz_dense (plusReferenceFromSource R) M hA hexp f
      (fun β=>(source_positive_detail_equiv R (f β)).1 (hf β)) hε
    exact ⟨g,(actual_multi_source_sign_equiv A g).2 hg,fun β=>(source_positive_detail_equiv R (g β)).2 (hDetail β),hErr⟩
  · intro l f hf ε hε
    obtain ⟨g,hg,hDetail,hErr⟩:=actual_finite_positive_detail_Riesz_dense (plusReferenceFromSource R) M hA hexp l f
      (fun β=>(source_finite_positive_detail_equiv R l (f β)).1 (hf β)) hε
    exact ⟨g,(actual_multi_source_sign_equiv A g).2 hg,
      fun β=>(source_finite_positive_detail_equiv R l (g β)).2 (hDetail β),hErr⟩
/-- Coordinatewise tolerance with a common finite tuple is converted
to the exact squared Hilbert tuple-norm tolerance. -/
lemma actual_tuple_square_tolerance (f g:Fin m→FreqL2 (d+1)){ε:ℝ}(hε:0<ε)
    (h:∀β,‖g β-f β‖<ε/((m:ℝ)+1)):
    Real.sqrt (∑β:Fin m,‖g β-f β‖^2)<ε:=by
  let δ:=ε/((m:ℝ)+1)
  have hδ:0≤δ:=by unfold δ;positivity
  have H:∑β:Fin m,‖g β-f β‖^2≤(m:ℝ)*δ^2:=by
    calc
      _≤∑β:Fin m,δ^2:=Finset.sum_le_sum (fun β _=>pow_le_pow_left₀ (norm_nonneg _) (h β).le 2)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul]
  apply (Real.sqrt_lt' hε).2
  refine H.trans_lt ?_
  have hm:0≤(m:ℝ):=Nat.cast_nonneg _
  have hM:(m:ℝ)<((m:ℝ)+1)^2:=by nlinarith [sq_nonneg (m:ℝ)]
  have hP:0<((m:ℝ)+1)^2:=by positivity
  unfold δ
  rw [div_pow,←mul_div_assoc,div_lt_iff₀ hP]
  simpa only [mul_comm] using mul_lt_mul_of_pos_right hM (sq_pos_of_pos hε)

/-- The literal product-Hilbert norm version of the original source
Theorem 5.1, for both its stated all-level and fixed-level assertions. -/
theorem actual_source_positive_detail_tuple_norm_dense (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A):
    (∀(f:Fin m→FreqL2 (d+1)),(∀β,sourcePositiveDetail R (f β))→∀ε:ℝ,0<ε→
      ∃g:Fin m→FreqL2 (d+1),SourceRieszMultiwavelet A g∧(∀β,sourcePositiveDetail R (g β))∧
        Real.sqrt (∑β:Fin m,‖g β-f β‖^2)<ε)∧
    (∀(l:ℕ)(f:Fin m→FreqL2 (d+1)),(∀β,sourceFinitePositiveDetail R l (f β))→∀ε:ℝ,0<ε→
      ∃g:Fin m→FreqL2 (d+1),SourceRieszMultiwavelet A g∧(∀β,sourceFinitePositiveDetail R l (g β))∧
        Real.sqrt (∑β:Fin m,‖g β-f β‖^2)<ε):=by
  have H:=actual_source_positive_detail_Riesz_dense R M hA hexp
  constructor
  · intro f hf ε hε
    obtain ⟨g,hG,hD,hE⟩:=H.1 f hf (ε/((m:ℝ)+1)) (by positivity)
    exact ⟨g,hG,hD,actual_tuple_square_tolerance f g hε hE⟩
  · intro l f hf ε hε
    obtain ⟨g,hG,hD,hE⟩:=H.2 l f hf (ε/((m:ℝ)+1)) (by positivity)
    exact ⟨g,hG,hD,actual_tuple_square_tolerance f g hε hE⟩

end
end R157
