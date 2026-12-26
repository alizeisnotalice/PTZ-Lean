import R157.ActualRealPositiveDetailDensity
import R157.ActualPositiveSourceConvention
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators lp
noncomputable section
set_option maxHeartbeats 1300000
variable {d m:ℕ}{A:Aut (d+1)}

/-- Actual real extension of source Thm5.1 in its minus-translation
normalization, both entire positive-detail closure and every fixed
finite band; the tuple tolerance is the literal product L² norm. -/
theorem actual_source_real_positive_detail_tuple_dense
    (R:SourceReferenceMultiwavelet A m)(hR:∀β,realLp (R.psi β))
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A):
    (∀(f:Fin m→FreqL2 (d+1)),(∀β,sourcePositiveDetail R (f β))→(∀β,realLp (f β))→
      ∀ε:ℝ,0<ε→∃g:Fin m→FreqL2 (d+1),SourceRieszMultiwavelet A g ∧ 
      (∀β,sourcePositiveDetail R (g β)) ∧ (∀β,realLp (g β)) ∧ 
      Real.sqrt (∑β:Fin m,‖g β-f β‖^2)<ε) ∧ 
    (∀(l:ℕ)(f:Fin m→FreqL2 (d+1)),(∀β,sourceFinitePositiveDetail R l (f β))→
      (∀β,realLp (f β))→∀ε:ℝ,0<ε→∃g:Fin m→FreqL2 (d+1),SourceRieszMultiwavelet A g ∧ 
      (∀β,sourceFinitePositiveDetail R l (g β)) ∧ (∀β,realLp (g β)) ∧ 
      Real.sqrt (∑β:Fin m,‖g β-f β‖^2)<ε):=by
  constructor
  · intro f hF hReal ε hε
    have hδ:0<ε/((m:ℝ)+1):=by positivity
    obtain ⟨g,hG,hD,hRealG,hE⟩:=actual_real_positive_detail_Riesz_dense
      (plusReferenceFromSource R) hR M hA hexp f
      (fun β=>(source_positive_detail_equiv R (f β)).1 (hF β)) hReal hδ
    exact ⟨g,(actual_multi_source_sign_equiv A g).2 hG,
      fun β=>(source_positive_detail_equiv R (g β)).2 (hD β),hRealG,
      actual_tuple_square_tolerance f g hε hE⟩
  · intro l f hF hReal ε hε
    have hδ:0<ε/((m:ℝ)+1):=by positivity
    obtain ⟨g,hG,hD,hRealG,hE⟩:=actual_finite_real_positive_detail_Riesz_dense
      (plusReferenceFromSource R) hR M hA hexp l f
      (fun β=>(source_finite_positive_detail_equiv R l (f β)).1 (hF β)) hReal hδ
    exact ⟨g,(actual_multi_source_sign_equiv A g).2 hG,
      fun β=>(source_finite_positive_detail_equiv R l (g β)).2 (hD β),hRealG,
      actual_tuple_square_tolerance f g hε hE⟩
end
end R157
