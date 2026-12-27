import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic

/-! Genuine signed-measure total variation of two physically coupled
outputs. The common good part cancels exactly; the variation cost
is twice the true mismatch probability. No proxy event or distance
definition is used. This is the source's Lemma8 coupling receiver. -/
noncomputable section
open scoped ENNReal
namespace Caloric.Actual
open Set Filter MeasureTheory

def signedMeasureTV {Y:Type*}[MeasurableSpace Y](μ ν:Measure Y)[IsFiniteMeasure μ][IsFiniteMeasure ν]:ℝ≥0∞:=
  (μ.toSignedMeasure-ν.toSignedMeasure).totalVariation univ

theorem actual_coupled_output_tv {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (P:Measure X)[IsFiniteMeasure P]{F G:X→Y}(hF:Measurable F)(hG:Measurable G)
    {B:Set X}(hB:MeasurableSet B)(hAgree:∀ᵐx∂P.restrict Bᶜ,F x=G x):
    signedMeasureTV (Measure.map F P) (Measure.map G P)≤2*P B := by
  let Q:=P.restrict B
  let R:=P.restrict Bᶜ
  let μ:=Measure.map F Q
  let ν:=Measure.map G Q
  let η:=Measure.map F R
  have hCommon:η=Measure.map G R:=Measure.map_congr hAgree
  have hParts:Q+R=P:=Measure.restrict_add_restrict_compl hB
  have hMF:Measure.map F P=μ+η:=by rw [←hParts,Measure.map_add _ _ hF]
  have hMG:Measure.map G P=ν+η:=by rw [←hParts,Measure.map_add _ _ hG,←hCommon]
  have hCancel:(Measure.map F P).toSignedMeasure-(Measure.map G P).toSignedMeasure=
      μ.toSignedMeasure-ν.toSignedMeasure := by
    rw [Measure.toSignedMeasure_congr hMF,Measure.toSignedMeasure_congr hMG,Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    abel
  unfold signedMeasureTV
  rw [hCancel,SignedMeasure.totalVariation_eq_variation,sub_eq_add_neg]
  apply (VectorMeasure.variation_add_le _).trans_eq
  rw [VectorMeasure.variation_neg,Measure.variation_toSignedMeasure,Measure.variation_toSignedMeasure]
  have hμ:μ univ=P B:=by unfold μ Q;rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  have hν:ν univ=P B:=by unfold ν Q;rw [Measure.map_apply hG MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  rw [Measure.add_apply,hμ,hν,two_mul]

theorem actual_coupled_output_tv_probability {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (P:Measure X)[IsProbabilityMeasure P]{F G:X→Y}(hF:Measurable F)(hG:Measurable G)
    [MeasurableEq Y]:
    signedMeasureTV (Measure.map F P) (Measure.map G P)≤2*P {x|F x≠G x} := by
  have hB:MeasurableSet {x|F x≠G x}:=(measurableSet_eq_fun hF hG).compl
  exact actual_coupled_output_tv P hF hG hB (by
    filter_upwards [ae_restrict_mem (μ:=P) hB.compl] with x hx
    exact not_not.mp hx)

end Caloric.Actual
