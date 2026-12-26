import R339.CSWZLindebergStep
namespace R339.CSWZ
open MeasureTheory Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

def sumLaw : List (Measure E)→Measure E
  | [] => Measure.dirac 0
  | μ :: L => μ∗sumLaw L

lemma sumLaw_probability (L:List (Measure E)) (hL:∀μ∈L,IsProbabilityMeasure μ):
    IsProbabilityMeasure (sumLaw L):=by
  induction L with
  |nil=>simp only [sumLaw];infer_instance
  |cons μ L ih=>
    haveI:=hL μ (List.mem_cons_self ..)
    haveI:=ih (fun ρ hρ=>hL ρ (List.mem_cons_of_mem μ hρ))
    simp only [sumLaw]
    infer_instance

lemma integrate_bounded_conv (μ ν:Measure E)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (f:E→ℝ) (hf:Continuous f) {B:ℝ} (hB:∀x,|f x|≤B) (x:E):
    (∫y,f (x+y) ∂(μ∗ν))=∫u,∫v,f (x+u+v) ∂ν ∂μ:=by
  unfold Measure.conv
  rw [integral_map (f:=fun y:E=>f (x+y)) (by fun_prop) ((hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable)]
  have hi:Integrable (fun p:E×E=>f (x+(p.1+p.2))) (μ.prod ν):=by
    refine (integrable_const B).mono' ((hf.comp (continuous_const.add (continuous_fst.add continuous_snd))).aestronglyMeasurable) ?_
    filter_upwards with p using hB (x+(p.1+p.2))
  rw [integral_prod _ hi]
  simp only [add_assoc]

lemma compare_integrated_expectations (ρ μ ν:Measure E) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f:E→ℝ) (hf:Continuous f) {B C:ℝ} (hB:∀x,|f x|≤B)
    (hC:∀x,|(∫y,f (x+y) ∂μ)-∫y,f (x+y) ∂ν|≤C) (x:E):
    |(∫y,f (x+y) ∂(ρ∗μ))-∫y,f (x+y) ∂(ρ∗ν)|≤C:=by
  rw [integrate_bounded_conv ρ μ f hf hB,integrate_bounded_conv ρ ν f hf hB]
  have hF:∀(σ:Measure E),[IsProbabilityMeasure σ]→
      Integrable (fun u=>∫v,f (x+u+v) ∂σ) ρ:=by
    intro σ _
    have hI:Integrable (fun p:E×E=>f (x+p.1+p.2)) (ρ.prod σ):=by
      refine (integrable_const B).mono' ((hf.comp ((continuous_const.add continuous_fst).add continuous_snd)).aestronglyMeasurable) ?_
      filter_upwards with p using hB (x+p.1+p.2)
    exact hI.integral_prod_left
  have hDiff:Integrable (fun u=>(∫v,f (x+u+v) ∂μ)-∫v,f (x+u+v) ∂ν) ρ:=(hF μ).sub (hF ν)
  rw [←integral_sub (hF μ) (hF ν)]
  calc
    _≤∫u,|(∫v,f (x+u+v) ∂μ)-∫v,f (x+u+v) ∂ν| ∂ρ:=abs_integral_le_integral_abs
    _≤∫_:E,C ∂ρ:=integral_mono hDiff.abs (integrable_const _) (fun u=>hC (x+u))
    _=_:=by simp

/-- Lindeberg telescoping for the actual laws of arbitrary finite
independent sums. The list records the genuine probability laws
before and after each replacement, never abstract errors. -/
theorem lindeberg_independent_sums (L:List (Measure E×Measure E))
    (hProb:∀p∈L,IsProbabilityMeasure p.1∧IsProbabilityMeasure p.2)
    (hMom:∀p∈L,sameMoments₂ p.1 p.2)
    (h3:∀p∈L,Integrable (fun y:E=>‖y‖^3) p.1∧Integrable (fun y:E=>‖y‖^3) p.2)
    (f:E→ℝ) (hf:ContDiff ℝ 3 f) {M B:ℝ}
    (hM:∀x,‖iteratedFDeriv ℝ 3 f x‖≤M) (hB:∀x,|f x|≤B):
    ∀x:E,|(∫y,f (x+y) ∂sumLaw (L.map Prod.fst))-∫y,f (x+y) ∂sumLaw (L.map Prod.snd)|≤
      (L.map fun p=>M/2*((∫y,‖y‖^3 ∂p.1)+∫y,‖y‖^3 ∂p.2)).sum:=by
  induction L with
  |nil=>intro x;simp
  |cons p L ih=>
    have hp:=hProb p (by simp)
    haveI:=hp.1
    haveI:=hp.2
    let μ:=sumLaw (L.map Prod.fst)
    let ν:=sumLaw (L.map Prod.snd)
    haveI: IsProbabilityMeasure μ:=sumLaw_probability _ (by intro m hm;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hm;exact (hProb z (by simp [hz])).1)
    haveI: IsProbabilityMeasure ν:=sumLaw_probability _ (by intro m hm;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hm;exact (hProb z (by simp [hz])).2)
    have hStep:=lindeberg_step p.1 p.2 (h3 p (by simp)).1 (h3 p (by simp)).2 (hMom p (by simp)) f hf hM hB
    have hTail:=ih (fun q hq=>hProb q (by simp [hq])) (fun q hq=>hMom q (by simp [hq])) (fun q hq=>h3 q (by simp [hq]))
    intro x
    simp only [List.map_cons,List.sum_cons,sumLaw]
    change |(∫y,f (x+y) ∂(p.1∗μ))-∫y,f (x+y) ∂(p.2∗ν)|≤_
    have hE1:=compare_integrated_expectations μ p.1 p.2 f hf.continuous hB hStep x
    rw [Measure.conv_comm μ p.1,Measure.conv_comm μ p.2] at hE1
    have hE2:=compare_integrated_expectations p.2 μ ν f hf.continuous hB hTail x
    calc
      _≤|(∫y,f (x+y) ∂(p.1∗μ))-∫y,f (x+y) ∂(p.2∗μ)|+|(∫y,f (x+y) ∂(p.2∗μ))-∫y,f (x+y) ∂(p.2∗ν)|:=by
        rw [show (∫y,f (x+y) ∂(p.1∗μ))-(∫y,f (x+y) ∂(p.2∗ν))=
          ((∫y,f (x+y) ∂(p.1∗μ))-(∫y,f (x+y) ∂(p.2∗μ)))+
          ((∫y,f (x+y) ∂(p.2∗μ))-(∫y,f (x+y) ∂(p.2∗ν))) by ring]
        exact abs_add_le _ _
      _≤_:=add_le_add hE1 hE2

end
end R339.CSWZ
