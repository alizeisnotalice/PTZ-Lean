import Caloric.ActualRenewalLiteralInputs
import Caloric.ActualRenewalOldPhaseReassembly

/-! Exact physical input and output reference changes of variables,
including every physical child in counting measure. No norm scaling
is inserted by these permutations. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

theorem actual_sibling_count_split (k:ℕ):
    MeasurePreserving
      (fun e:Fin (k+1)→Bool=>actualBinaryWordSplit k e)
      (Measure.count:Measure (Fin (k+1)→Bool))
      ((Measure.count:Measure (Fin k→Bool)).prod (Measure.count:Measure Bool)):=by
  have hm:Measurable (fun e:Fin (k+1)→Bool=>actualBinaryWordSplit k e):=measurable_of_countable _
  refine ⟨hm,?_⟩
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_map hH hm,lintegral_prod _ hH.aemeasurable]
  simp_rw [lintegral_count]
  rw [←ENNReal.tsum_prod']
  exact (actualBinaryWordSplit k).tsum_eq H

/-- Physical clock/time/count record permutation. This is useful for
both original old-coordinates and genuine full output phases. -/
def actualSiblingRecordSplit {A:Type*}(k:ℕ):
    ((A×ℝ)×(Fin (k+1)→Bool))→((A×(Fin k→Bool))×(ℝ×Bool)):=
  fun z=>((z.1.1,actualWordParent z.2),(z.1.2,z.2 (Fin.last k)))

theorem actualSiblingRecordSplit_preserving {A:Type*}[MeasurableSpace A](μ:Measure A)[SigmaFinite μ](k:ℕ):
    MeasurePreserving (actualSiblingRecordSplit (A:=A) k)
      ((μ.prod (volume:Measure ℝ)).prod (Measure.count:Measure (Fin (k+1)→Bool)))
      ((μ.prod (Measure.count:Measure (Fin k→Bool))).prod ((volume:Measure ℝ).prod (Measure.count:Measure Bool))):=by
  let P:=Fin k→Bool
  let I:=Fin (k+1)→Bool
  let t:Measure ℝ:=volume
  let p:Measure P:=Measure.count
  let b:Measure Bool:=Measure.count
  let e:I≃ᵐP×Bool:=
    ⟨actualBinaryWordSplit k,measurable_of_countable _,measurable_of_countable _⟩
  have he:MeasurePreserving e (Measure.count:Measure I) (p.prod b):=actual_sibling_count_split k
  let a:((A×ℝ)×(P×Bool))≃ᵐA×(ℝ×(P×Bool)):=MeasurableEquiv.prodAssoc
  let a₁:(ℝ×(P×Bool))≃ᵐ((ℝ×P)×Bool):=MeasurableEquiv.prodAssoc.symm
  let a₂:((ℝ×P)×Bool)≃ᵐ((P×ℝ)×Bool):=
    MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)
  let a₃:((P×ℝ)×Bool)≃ᵐP×(ℝ×Bool):=MeasurableEquiv.prodAssoc
  let A':A×(ℝ×(P×Bool))≃ᵐA×(P×(ℝ×Bool)):=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) ((a₁.trans a₂).trans a₃)
  let B':A×(P×(ℝ×Bool))≃ᵐ(A×P)×(ℝ×Bool):=MeasurableEquiv.prodAssoc.symm
  have h₀:MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (A×ℝ)) e)
      ((μ.prod t).prod (Measure.count:Measure I)) ((μ.prod t).prod (p.prod b)):=
    (MeasurePreserving.id (μ.prod t)).prod he
  have h₁:MeasurePreserving a ((μ.prod t).prod (p.prod b)) (μ.prod (t.prod (p.prod b))):=
    measurePreserving_prodAssoc μ t (p.prod b)
  have hA₁:MeasurePreserving a₁ (t.prod (p.prod b)) ((t.prod p).prod b):=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc t p b)
  have hA₂:MeasurePreserving a₂ ((t.prod p).prod b) ((p.prod t).prod b):=
    (show MeasurePreserving (Prod.swap:ℝ×P→P×ℝ) (t.prod p) (p.prod t) from ⟨measurable_swap,Measure.prod_swap⟩).prod (MeasurePreserving.id b)
  have hA₃:MeasurePreserving a₃ ((p.prod t).prod b) (p.prod (t.prod b)):=
    measurePreserving_prodAssoc p t b
  have hA:MeasurePreserving A' (μ.prod (t.prod (p.prod b))) (μ.prod (p.prod (t.prod b))):=
    (MeasurePreserving.id μ).prod (hA₃.comp (hA₂.comp hA₁))
  have hB:MeasurePreserving B' (μ.prod (p.prod (t.prod b))) ((μ.prod p).prod (t.prod b)):=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ p (t.prod b))
  exact hB.comp (hA.comp (h₁.comp h₀))

theorem actualSiblingRecord_lintegral {A:Type*}[MeasurableSpace A](μ:Measure A)[SigmaFinite μ]
    (k:ℕ)(F:((A×ℝ)×(Fin (k+1)→Bool))→ℝ≥0∞)(hF:Measurable F):
    (∫⁻z,F z∂(μ.prod (volume:Measure ℝ)).prod (Measure.count:Measure (Fin (k+1)→Bool)))=
      ∫⁻z,F ((z.1.1,z.2.1),actualCantorChild z.1.2 z.2.2)
        ∂(μ.prod (Measure.count:Measure (Fin k→Bool))).prod ((volume:Measure ℝ).prod (Measure.count:Measure Bool)):=by
  let V:((A×(Fin k→Bool))×(ℝ×Bool))→((A×ℝ)×(Fin (k+1)→Bool)):=
    fun z=>((z.1.1,z.2.1),actualCantorChild z.1.2 z.2.2)
  have hC:Measurable (fun z:(Fin k→Bool)×Bool=>actualCantorChild z.1 z.2):=measurable_of_countable _
  have hV:Measurable V:=(measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (hC.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  have he:=actualSiblingRecordSplit_preserving μ k
  change _=∫⁻z,(F∘V) z∂((μ.prod (Measure.count:Measure (Fin k→Bool))).prod ((volume:Measure ℝ).prod (Measure.count:Measure Bool)))
  rw [←he.map_eq,lintegral_map (hF.comp hV) he.measurable]
  apply lintegral_congr
  intro x
  change F x=F (V (actualSiblingRecordSplit k x))
  have h:(actualBinaryWordSplit k).symm ((actualWordParent x.2),x.2 (Fin.last k))=x.2:=
    (actualBinaryWordSplit k).symm_apply_apply x.2
  rw [show V (actualSiblingRecordSplit k x)=x by
    change ((x.1.1,x.1.2),actualCantorChild (actualWordParent x.2) (x.2 (Fin.last k)))=x
    rw [show actualCantorChild (actualWordParent x.2) (x.2 (Fin.last k))=x.2 from h]]

/-- Move the independent phase in front of a whole time/bit pair. -/
theorem actualSwapMiddle_preserving {A B C:Type*}[MeasurableSpace A][MeasurableSpace B][MeasurableSpace C]
    (μ:Measure A)[SigmaFinite μ](ν:Measure B)[SigmaFinite ν](τ:Measure C)[SigmaFinite τ]:
    MeasurePreserving (fun z:(A×B)×C=>((z.1.1,z.2),z.1.2))
      ((μ.prod ν).prod τ) ((μ.prod τ).prod ν):=by
  let e:(A×B)×C≃ᵐA×(B×C):=MeasurableEquiv.prodAssoc
  let f:A×(B×C)≃ᵐA×(C×B):=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm
  let g:A×(C×B)≃ᵐ(A×C)×B:=MeasurableEquiv.prodAssoc.symm
  have he:MeasurePreserving e ((μ.prod ν).prod τ) (μ.prod (ν.prod τ)):=
    measurePreserving_prodAssoc μ ν τ
  have hf:MeasurePreserving f (μ.prod (ν.prod τ)) (μ.prod (τ.prod ν)):=
    (MeasurePreserving.id μ).prod (show MeasurePreserving (Prod.swap:B×C→C×B) (ν.prod τ) (τ.prod ν) from ⟨measurable_swap,Measure.prod_swap⟩)
  have hg:MeasurePreserving g (μ.prod (τ.prod ν)) ((μ.prod τ).prod ν):=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ τ ν)
  exact hg.comp (hf.comp he)

theorem actualSiblingRecordPhase_lintegral {A C:Type*}[MeasurableSpace A][MeasurableSpace C]
    (μ:Measure A)[SigmaFinite μ](τ:Measure C)[SigmaFinite τ]
    (k:ℕ)(F:(((A×ℝ)×(Fin (k+1)→Bool))×C)→ℝ≥0∞)(hF:Measurable F):
    (∫⁻z,F z∂((μ.prod (volume:Measure ℝ)).prod (Measure.count:Measure (Fin (k+1)→Bool))).prod τ)=
      ∫⁻z,F (((z.1.1.1,z.2.1),actualCantorChild z.1.1.2 z.2.2),z.1.2)
        ∂((μ.prod (Measure.count:Measure (Fin k→Bool))).prod τ).prod
          ((volume:Measure ℝ).prod (Measure.count:Measure Bool)):=by
  let P:=Fin k→Bool
  let I:=Fin (k+1)→Bool
  let T:=((μ.prod (Measure.count:Measure P)).prod τ).prod
    ((volume:Measure ℝ).prod (Measure.count:Measure Bool))
  let G:(((A×P)×C)×(ℝ×Bool))→ℝ≥0∞:=
    fun z=>F (((z.1.1.1,z.2.1),actualCantorChild z.1.1.2 z.2.2),z.1.2)
  have hChild:Measurable (fun z:P×Bool=>actualCantorChild z.1 z.2):=measurable_of_countable _
  have hG:Measurable G:=hF.comp (((measurable_fst.fst.fst.prodMk measurable_snd.fst).prodMk
    (hChild.comp (measurable_fst.fst.snd.prodMk measurable_snd.snd))).prodMk measurable_fst.snd)
  have he:MeasurePreserving (fun z:(((A×ℝ)×I)×C)=>
      (actualSiblingRecordSplit k z.1,z.2))
      (((μ.prod (volume:Measure ℝ)).prod (Measure.count:Measure I)).prod τ)
      (((μ.prod (Measure.count:Measure P)).prod ((volume:Measure ℝ).prod (Measure.count:Measure Bool))).prod τ):=
    (actualSiblingRecordSplit_preserving μ k).prod (MeasurePreserving.id τ)
  have hf:=actualSwapMiddle_preserving (μ.prod (Measure.count:Measure P))
    ((volume:Measure ℝ).prod (Measure.count:Measure Bool)) τ
  have hp:=hf.comp he
  change (∫⁻z,F z∂_)=∫⁻z,G z∂T
  unfold T
  rw [←hp.map_eq,lintegral_map hG hp.measurable]
  apply lintegral_congr
  intro x
  change F x=F (((x.1.1.1,x.1.1.2),
    actualCantorChild (actualWordParent x.1.2) (x.1.2 (Fin.last k))),x.2)
  rw [show actualCantorChild (actualWordParent x.1.2) (x.1.2 (Fin.last k))=x.1.2 from
    (actualBinaryWordSplit k).symm_apply_apply x.1.2]

end Caloric.Actual
