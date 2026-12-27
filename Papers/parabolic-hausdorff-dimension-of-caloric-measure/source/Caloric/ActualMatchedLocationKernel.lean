import Caloric.ActualKernelTVInput
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Measurable common-mark coupling for real physical next locations.
Given finite joint output laws (mark, spatial location), first match
the entire mark law by its genuine common positive measure; then
sample BOTH locations through their actual conditional kernels. The
result is a subkernel with identical mark and dominated marginals.
This is the disintegration step required for repeated Lemma8 b₂. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function

variable {S Y X Z:Type*}[MeasurableSpace S][MeasurableSpace Y][MeasurableEq Y]
    [MeasurableSpace.CountablyGenerated Y][MeasurableSpace X][StandardBorelSpace X]
    [MeasurableSpace Z][StandardBorelSpace Z][Nonempty X][Nonempty Z]

/-- The common time/label mark is single, so differing compact
coordinates can never alter the matched mark. -/
def actualMatchedLocationKernel (κ:Kernel S (Y×X))(η:Kernel S (Y×Z))
    [IsFiniteKernel κ][IsFiniteKernel η]:Kernel S (Y×(X×Z)):=
  actualCommonKernel κ.fst η.fst ⊗ₖ (κ.condKernel ×ₖ η.condKernel)

instance (κ:Kernel S (Y×X))(η:Kernel S (Y×Z))[IsFiniteKernel κ][IsFiniteKernel η]:
    IsFiniteKernel (actualMatchedLocationKernel κ η):=by unfold actualMatchedLocationKernel;infer_instance

lemma actualMatchedLocationKernel_fst (κ:Kernel S (Y×X))(η:Kernel S (Y×Z))
    [IsFiniteKernel κ][IsFiniteKernel η]:
    (actualMatchedLocationKernel κ η).fst=actualCommonKernel κ.fst η.fst:=by
  unfold actualMatchedLocationKernel;exact Kernel.fst_compProd _ _

lemma actualCommonKernel_le_left (κ η:Kernel S Y)[IsFiniteKernel κ][IsFiniteKernel η]:
    ∀s,actualCommonKernel κ η s≤κ s:=by
  intro s;rw [actualCommonKernel_apply];exact Measure.sub_le

lemma actualCommonKernel_le_right (κ η:Kernel S Y)[IsFiniteKernel κ][IsFiniteKernel η]:
    ∀s,actualCommonKernel κ η s≤η s:=by
  intro s
  rw [actualCommonKernel_apply]
  have h:η s=commonCouplingPart (κ s) (η s)+(η s-κ s):=(genuine_common_part_decomposition (κ s) (η s)).2.symm
  calc
    _≤commonCouplingPart (κ s) (η s)+(η s-κ s):=Measure.le_add_right le_rfl
    _=η s:=h.symm

/-- First full MARK+LOCATION marginal is bounded by the actual
first law, not just its collapsed time/label distribution. -/
theorem actualMatchedLocationKernel_left (κ:Kernel S (Y×X))(η:Kernel S (Y×Z))
    [IsFiniteKernel κ][IsFiniteKernel η](s:S):
    Measure.map (fun w:Y×(X×Z)=>(w.1,w.2.1)) (actualMatchedLocationKernel κ η s)≤κ s:=by
  let f (w:Y×(X×Z)):= (w.1,w.2.1)
  have hf:Measurable f:=measurable_fst.prodMk measurable_snd.fst
  apply Measure.le_iff.mpr;intro B hB
  rw [Measure.map_apply hf hB,actualMatchedLocationKernel,Kernel.compProd_apply (hf hB)]
  have he(y:Y):(κ.condKernel ×ₖ η.condKernel) (s,y) (Prod.mk y ⁻¹' (f ⁻¹' B))=
      κ.condKernel (s,y) (Prod.mk y ⁻¹' B):=by
    have hSet:Prod.mk y ⁻¹' (f ⁻¹' B)=(Prod.mk y ⁻¹' B)×ˢ (univ:Set Z):=by ext p;simp [f]
    rw [hSet,Kernel.prod_apply_prod,measure_univ,mul_one]
  simp_rw [he]
  apply (lintegral_mono' (actualCommonKernel_le_left κ.fst η.fst s) le_rfl).trans_eq
  rw [←Kernel.compProd_apply hB,Kernel.disintegrate κ κ.condKernel]

/-- Second physical marginal, proved with the same true conditional
kernel rather than a new averaged compact-location model. -/
theorem actualMatchedLocationKernel_right (κ:Kernel S (Y×X))(η:Kernel S (Y×Z))
    [IsFiniteKernel κ][IsFiniteKernel η](s:S):
    Measure.map (fun w:Y×(X×Z)=>(w.1,w.2.2)) (actualMatchedLocationKernel κ η s)≤η s:=by
  let f (w:Y×(X×Z)):=(w.1,w.2.2)
  have hf:Measurable f:=measurable_fst.prodMk measurable_snd.snd
  apply Measure.le_iff.mpr;intro B hB
  rw [Measure.map_apply hf hB,actualMatchedLocationKernel,Kernel.compProd_apply (hf hB)]
  have he(y:Y):(κ.condKernel ×ₖ η.condKernel) (s,y) (Prod.mk y ⁻¹' (f ⁻¹' B))=
      η.condKernel (s,y) (Prod.mk y ⁻¹' B):=by
    have hSet:Prod.mk y ⁻¹' (f ⁻¹' B)=(univ:Set X)×ˢ(Prod.mk y ⁻¹' B):=by ext p;simp [f]
    rw [hSet,Kernel.prod_apply_prod,measure_univ,one_mul]
  simp_rw [he]
  apply (lintegral_mono' (actualCommonKernel_le_right κ.fst η.fst s) le_rfl).trans_eq
  rw [←Kernel.compProd_apply hB,Kernel.disintegrate η η.condKernel]

/-- The exact discarded common-mark mass for true probability
laws is half their genuine signed total variation. -/
theorem actualMatchedLocationKernel_defect (κ:Kernel S (Y×X))(η:Kernel S (Y×Z))
    [IsMarkovKernel κ][IsMarkovKernel η](s:S):
    2*(1-actualMatchedLocationKernel κ η s univ)=signedMeasureTV (κ.fst s) (η.fst s):=by
  have hF:=actualMatchedLocationKernel_fst κ η
  have hu:actualMatchedLocationKernel κ η s univ=actualCommonKernel κ.fst η.fst s univ:=by
    have h:=congrArg (fun K:Kernel S Y=>K s univ) hF
    rw [Kernel.fst_apply'] at h
    · simpa using h
    · exact MeasurableSet.univ
  rw [hu,actualCommonKernel_apply]
  have h:= (genuine_common_part_decomposition (κ.fst s) (η.fst s)).1
  have he:1-commonCouplingPart (κ.fst s) (η.fst s) univ=((κ.fst s)-(η.fst s)) univ:=by
    have h1:=congrArg (fun μ:Measure Y=>μ univ) h
    have h2:commonCouplingPart (κ.fst s) (η.fst s) univ+((κ.fst s)-(η.fst s)) univ=1:=by
      simpa only [Measure.add_apply,measure_univ] using h1
    rw [←h2,ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  rw [he]
  exact (genuine_residual_tv (κ.fst s) (η.fst s)).symm

end Caloric.Actual
