import R157.ActualRealPositiveSourceScope
import R157.ActualRealHilbertIdentifications
namespace R157
open Set Filter MeasureTheory Complex
open scoped Topology ENNReal lp ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d m:ℕ}{A:Aut (d+1)}

lemma actualRealL2Embed_part (f:FreqL2 (d+1))(hf:realLp f):
    actualRealL2Embed (d+1) (actualRealL2Part (d+1) f)=f:=by
  exact congrArg Subtype.val ((actualRealL2Iso d).apply_symm_apply
    ⟨f,(realPhysicalSubspace_mem f).2 hf⟩)
lemma actualRealL2Part_embed (f:ActualRealL2 (d+1)):
    actualRealL2Part (d+1) (actualRealL2Embed (d+1) f)=f:=
  (actualRealL2Iso d).symm_apply_apply f

/-- Actual affine normalization on genuine real-valued functions,
with the same source-space minus sign convention as complex synthesis. -/
def actualRealSpatialAffine (A:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:ActualRealL2 (d+1)):
    ActualRealL2 (d+1):=
  actualRealL2Part (d+1) (actualSpatialAffine A j k (actualRealL2Embed (d+1) f))

lemma actualRealSpatialAffine_embed (A:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:ActualRealL2 (d+1)):
    actualRealL2Embed (d+1) (actualRealSpatialAffine A j k f)=
      actualSpatialAffine A j k (actualRealL2Embed (d+1) f):=by
  unfold actualRealSpatialAffine
  apply actualRealL2Embed_part
  exact actualSpatialAffine_real A j k (actualRealL2Embed_real f)

lemma actualRealSpatialAffine_ae (A:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:ActualRealL2 (d+1)):
    actualRealSpatialAffine A j k f=ᵐ[volume]
      (fun x=>Real.sqrt ((detAbs A)^j)*f ((A^j) x+latticeVec k)):=by
  unfold actualRealSpatialAffine
  have h:=actualRealL2Part_ae (actualSpatialAffine A j k (actualRealL2Embed (d+1) f))
  have h2:=actualSpatialAffine_ae A j k (actualRealL2Embed (d+1) f)
  have h3:=(actualAffine_quasi A j k).ae_eq_comp (actualRealL2Embed_ae f)
  filter_upwards [h,h2,h3] with x h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1,h2,h3,←Complex.ofReal_mul,Complex.ofReal_re]

def RealSourceRieszMultiwavelet (A:Aut (d+1))(g:Fin m→ActualRealL2 (d+1)):Prop:=
  ∃U:ℓ²(MultiIndex (d+1) m,ℝ)≃L[ℝ]ActualRealL2 (d+1),
    ∀v:MultiIndex (d+1) m,U (lp.single 2 v 1)=actualRealSpatialAffine A v.1.1 (-v.1.2) (g v.2)

theorem actual_source_complex_Riesz_real_receiver (A:Aut (d+1))(g:Fin m→FreqL2 (d+1))
    (hG:SourceRieszMultiwavelet A g)(hReal:∀β,realLp (g β)):
    RealSourceRieszMultiwavelet A (fun β=>actualRealL2Part (d+1) (g β)):=by
  classical
  obtain ⟨U,hU⟩:=hG
  have hAtom:∀v:MultiIndex (d+1) m,realLp (U (lp.single 2 v (1:ℂ))):=by
    intro v
    rw [hU]
    exact actualSpatialAffine_real A _ _ (hReal _)
  refine ⟨actualRealRieszSynthesis U hAtom,?_⟩
  intro v
  have h:=actualRealRieszSynthesis_single U hAtom v
  rw [hU] at h
  apply (actualRealL2Iso d).injective
  apply Subtype.ext
  change actualRealL2Embed (d+1) _=actualRealL2Embed (d+1) _
  rw [actualRealSpatialAffine_embed,actualRealL2Embed_part _ (hReal _)]
  exact h

/-- Original real-reference / real-target extension in the literal real
function Hilbert space; positive-detail membership is detected by the
same genuine reference after the isometric complex embedding. -/
theorem actual_source_real_Hilbert_positive_detail_dense
    (R:SourceReferenceMultiwavelet A m)(hR:∀β,realLp (R.psi β))
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A):
    (∀(f:Fin m→ActualRealL2 (d+1)),
      (∀β,sourcePositiveDetail R (actualRealL2Embed (d+1) (f β)))→
      ∀ε:ℝ,0<ε→∃g:Fin m→ActualRealL2 (d+1),RealSourceRieszMultiwavelet A g ∧
      (∀β,sourcePositiveDetail R (actualRealL2Embed (d+1) (g β))) ∧
      Real.sqrt (∑β:Fin m,‖g β-f β‖^2)<ε) ∧
    (∀(l:ℕ)(f:Fin m→ActualRealL2 (d+1)),
      (∀β,sourceFinitePositiveDetail R l (actualRealL2Embed (d+1) (f β)))→
      ∀ε:ℝ,0<ε→∃g:Fin m→ActualRealL2 (d+1),RealSourceRieszMultiwavelet A g ∧
      (∀β,sourceFinitePositiveDetail R l (actualRealL2Embed (d+1) (g β))) ∧
      Real.sqrt (∑β:Fin m,‖g β-f β‖^2)<ε):=by
  have H:=actual_source_real_positive_detail_tuple_dense R hR M hA hexp
  constructor
  · intro f hF ε hε
    obtain ⟨g,hG,hD,hReal,hE⟩:=H.1 (fun β=>actualRealL2Embed (d+1) (f β))
      hF (fun β=>actualRealL2Embed_real (f β)) ε hε
    refine ⟨(fun β=>actualRealL2Part (d+1) (g β)),actual_source_complex_Riesz_real_receiver A g hG hReal,
      fun β=>by rw [actualRealL2Embed_part _ (hReal β)];exact hD β,?_⟩
    have hN:∀β:Fin m,‖actualRealL2Part (d+1) (g β)-f β‖=
        ‖g β-actualRealL2Embed (d+1) (f β)‖:=by
      intro β
      rw [←actualRealL2Embed_norm (actualRealL2Part (d+1) (g β)-f β),map_sub,
        actualRealL2Embed_part _ (hReal β)]
    simp_rw [hN]
    exact hE
  · intro l f hF ε hε
    obtain ⟨g,hG,hD,hReal,hE⟩:=H.2 l (fun β=>actualRealL2Embed (d+1) (f β))
      hF (fun β=>actualRealL2Embed_real (f β)) ε hε
    refine ⟨(fun β=>actualRealL2Part (d+1) (g β)),actual_source_complex_Riesz_real_receiver A g hG hReal,
      fun β=>by rw [actualRealL2Embed_part _ (hReal β)];exact hD β,?_⟩
    have hN:∀β:Fin m,‖actualRealL2Part (d+1) (g β)-f β‖=
        ‖g β-actualRealL2Embed (d+1) (f β)‖:=by
      intro β
      rw [←actualRealL2Embed_norm (actualRealL2Part (d+1) (g β)-f β),map_sub,
        actualRealL2Embed_part _ (hReal β)]
    simp_rw [hN]
    exact hE
end
end R157
