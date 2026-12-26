import R157.LatticeConjugation
import R157.LpIndexEquiv
namespace R157
open Set Filter MeasureTheory
open scoped lp ENNReal
noncomputable section
variable {d:ℕ}
def negateTranslationIndex (d:ℕ):WaveIndex d≃WaveIndex d where
  toFun v:=(v.1,-v.2)
  invFun v:=(v.1,-v.2)
  left_inv v:=by rcases v with ⟨i,k⟩;simp
  right_inv v:=by rcases v with ⟨i,k⟩;simp

/-- Literal source T_k f(x)=f(x-k). The preceding chart uses plus
translations. This is exactly relabeling the full lattice, not an
analytic restriction and not a different Riesz norm. -/
def sourceLatticeAffine (A M:Aut (d+1))(j:ℤ)(k:ZVec (d+1)):FreqL2 (d+1)≃ₗᵢ[ℂ]FreqL2 (d+1):=
  latticeAffine A M j (-k)
lemma sourceLatticeAffine_ae (A M:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:FreqL2 (d+1)):
    sourceLatticeAffine A M j k f=ᵐ[volume] (fun x=>(Real.sqrt ((detAbs A)^j):ℂ)*f ((A^j) x-M (latticeVec k))):=by
  simpa [sourceLatticeAffine,latticeVec_neg,sub_eq_add_neg,map_neg] using latticeAffine_ae A M j (-k) f

def SourceLatticeRieszWavelet (A M:Aut (d+1))(g:FreqL2 (d+1)):Prop:=
  ∃ U:ℓ²(WaveIndex (d+1),ℂ)≃L[ℂ]FreqL2 (d+1),
    ∀v:WaveIndex (d+1),U (lp.single 2 v 1)=sourceLatticeAffine A M v.1 v.2 g

theorem source_translation_Riesz_equiv (A M:Aut (d+1))(g:FreqL2 (d+1)):
    SourceLatticeRieszWavelet A M g ↔ ActualLatticeRieszWavelet A M g:=by
  classical
  constructor <;> rintro ⟨U,hU⟩ <;>
    refine ⟨(lpReindex (negateTranslationIndex (d+1))).toContinuousLinearEquiv.trans U,?_⟩ <;>
    intro v
  · change U (lpReindex (negateTranslationIndex (d+1)) (lp.single 2 v 1))=_
    rw [lpReindex_single,hU]
    rcases v with ⟨j,k⟩
    simp [sourceLatticeAffine,negateTranslationIndex]
  · change U (lpReindex (negateTranslationIndex (d+1)) (lp.single 2 v 1))=_
    rw [lpReindex_single,hU]
    rfl
end
end R157
