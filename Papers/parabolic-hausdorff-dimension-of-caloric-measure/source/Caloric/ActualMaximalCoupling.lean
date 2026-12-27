import Caloric.ActualCouplingVariation
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Mathlib.MeasureTheory.Measure.Prod

/-! Explicit actual maximal coupling of arbitrary two probability
measures: diagonal common part plus independent residual product.
Hahn–Jordan positive/negative measures identify the mismatch cost as
half the true signed-measure total variation. This is a physical
measure result, not an assumed coupling kernel. -/
noncomputable section
open scoped ENNReal
namespace Caloric.Actual
open Set Filter MeasureTheory

variable {Y:Type*}[MeasurableSpace Y]

def commonCouplingPart (μ ν:Measure Y):Measure Y:=μ-(μ-ν)
instance commonCouplingPart_finite (μ ν:Measure Y)[IsFiniteMeasure μ]:
    IsFiniteMeasure (commonCouplingPart μ ν) := by
  unfold commonCouplingPart
  infer_instance

def couplingResidualMass (μ ν:Measure Y):ℝ≥0∞:=(μ-ν) univ

def actualMaximalCoupling (μ ν:Measure Y):Measure (Y×Y):=
  Measure.map (fun y=>(y,y)) (commonCouplingPart μ ν)+
    (couplingResidualMass μ ν)⁻¹ • (μ-ν).prod (ν-μ)

lemma genuine_common_part_decomposition (μ ν:Measure Y)[IsFiniteMeasure μ][IsFiniteMeasure ν]:
    commonCouplingPart μ ν+(μ-ν)=μ ∧ commonCouplingPart μ ν+(ν-μ)=ν := by
  let cm:=commonCouplingPart μ ν
  let cm':=commonCouplingPart ν μ
  have hμ:cm+(μ-ν)=μ:=Measure.sub_add_cancel_of_le Measure.sub_le
  have hν:cm'+(ν-μ)=ν:=Measure.sub_add_cancel_of_le Measure.sub_le
  have hμS:cm.toSignedMeasure+(μ-ν).toSignedMeasure=μ.toSignedMeasure:=by rw [←Measure.toSignedMeasure_add,Measure.toSignedMeasure_congr hμ]
  have hνS:cm'.toSignedMeasure+(ν-μ).toSignedMeasure=ν.toSignedMeasure:=by rw [←Measure.toSignedMeasure_add,Measure.toSignedMeasure_congr hν]
  have hDiff:μ.toSignedMeasure-ν.toSignedMeasure=(μ-ν).toSignedMeasure-(ν-μ).toSignedMeasure :=
    Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub
  have hAdd:μ.toSignedMeasure+(ν-μ).toSignedMeasure=ν.toSignedMeasure+(μ-ν).toSignedMeasure := by
    calc
      _=(μ.toSignedMeasure-ν.toSignedMeasure)+ν.toSignedMeasure+(ν-μ).toSignedMeasure:=by abel
      _=_:=by rw [hDiff];abel
  have hEq:cm=cm' := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp (by
    calc
      cm.toSignedMeasure=μ.toSignedMeasure-(μ-ν).toSignedMeasure:=by rw [←hμS];abel
      _=(μ.toSignedMeasure+(ν-μ).toSignedMeasure)-((μ-ν).toSignedMeasure+(ν-μ).toSignedMeasure):=by abel
      _=ν.toSignedMeasure-(ν-μ).toSignedMeasure:=by rw [hAdd];abel
      _=cm'.toSignedMeasure:=by rw [←hνS];abel)
  refine ⟨hμ,?_⟩
  change cm+(ν-μ)=ν
  rw [hEq]
  exact hν

lemma genuine_residual_mass_eq (μ ν:Measure Y)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]:
    (μ-ν) univ=(ν-μ) univ := by
  obtain ⟨hμ,hν⟩:=genuine_common_part_decomposition μ ν
  have hμ':=congrArg (fun Q:Measure Y=>Q univ) hμ
  have hν':=congrArg (fun Q:Measure Y=>Q univ) hν
  rw [Measure.add_apply,show μ univ=1 from measure_univ] at hμ'
  rw [Measure.add_apply,show ν univ=1 from measure_univ] at hν'
  apply (ENNReal.add_right_inj (measure_ne_top (commonCouplingPart μ ν) univ)).mp
  rw [hμ',hν']

lemma genuine_residual_tv (μ ν:Measure Y)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]:
    signedMeasureTV μ ν=2*couplingResidualMass μ ν := by
  unfold signedMeasureTV couplingResidualMass SignedMeasure.totalVariation
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub]
  change ((μ-ν)+(ν-μ)) univ=_
  rw [Measure.add_apply,←genuine_residual_mass_eq μ ν,two_mul]

/-- True common diagonal + independent residual measure has the exact
two probability marginals. The zero residual case is handled without
dividing a nonzero mass by zero. -/
theorem actual_maximal_coupling_marginals (μ ν:Measure Y)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]:
    (actualMaximalCoupling μ ν).fst=μ ∧ (actualMaximalCoupling μ ν).snd=ν := by
  let cm:=commonCouplingPart μ ν
  let q:=μ-ν
  let r:=ν-μ
  let m:=couplingResidualMass μ ν
  obtain ⟨hμ,hν⟩:=genuine_common_part_decomposition μ ν
  have hm:q univ=m:=rfl
  have hr:r univ=m:=(genuine_residual_mass_eq μ ν).symm
  have hmfin:m≠⊤:=measure_ne_top q univ
  have hDiagF:Measure.map Prod.fst (Measure.map (fun y:Y=>(y,y)) cm)=cm:=by
    have hD:Measurable (fun y:Y=>(y,y)):=measurable_id.prodMk measurable_id
    rw [Measure.map_map measurable_fst hD]
    change Measure.map id cm=cm
    exact Measure.map_id
  have hDiagS:Measure.map Prod.snd (Measure.map (fun y:Y=>(y,y)) cm)=cm:=by
    have hD:Measurable (fun y:Y=>(y,y)):=measurable_id.prodMk measurable_id
    rw [Measure.map_map measurable_snd hD]
    change Measure.map id cm=cm
    exact Measure.map_id
  have hQF:Measure.map Prod.fst (m⁻¹ • q.prod r)=q := by
    by_cases hm0:m=0
    · have hq:q=0:=Measure.measure_univ_eq_zero.mp (hm.trans hm0)
      have hr0:r=0:=Measure.measure_univ_eq_zero.mp (hr.trans hm0)
      simp [hq,hr0]
    · rw [Measure.map_smul,Measure.map_fst_prod,hr,smul_smul,ENNReal.inv_mul_cancel hm0 hmfin,one_smul]
      exact measurable_fst.aemeasurable
  have hQS:Measure.map Prod.snd (m⁻¹ • q.prod r)=r := by
    by_cases hm0:m=0
    · have hq:q=0:=Measure.measure_univ_eq_zero.mp (hm.trans hm0)
      have hr0:r=0:=Measure.measure_univ_eq_zero.mp (hr.trans hm0)
      simp [hq,hr0]
    · rw [Measure.map_smul,Measure.map_snd_prod,hm,smul_smul,ENNReal.inv_mul_cancel hm0 hmfin,one_smul]
      exact measurable_snd.aemeasurable
  constructor
  · unfold actualMaximalCoupling Measure.fst
    rw [Measure.map_add _ _ measurable_fst,hDiagF,hQF]
    exact hμ
  · unfold actualMaximalCoupling Measure.snd
    rw [Measure.map_add _ _ measurable_snd,hDiagS,hQS]
    exact hν

/-- The mismatch cost of the explicit maximal coupling is at most
half the genuine signed TV. Combined with the converse coupling
inequality this is exact maximality. -/
theorem actual_maximal_coupling_mismatch (μ ν:Measure Y)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    [MeasurableEq Y]:
    2*(actualMaximalCoupling μ ν) {z:Y×Y|z.1≠z.2}≤signedMeasureTV μ ν := by
  let cm:=commonCouplingPart μ ν
  let q:=μ-ν
  let r:=ν-μ
  let m:=couplingResidualMass μ ν
  let E:Set (Y×Y):={z|z.1≠z.2}
  have hE:MeasurableSet E:=(measurableSet_eq_fun measurable_fst measurable_snd).compl
  have he:Measure.map (fun y:Y=>(y,y)) cm E=0 := by
    have hD:Measurable (fun y:Y=>(y,y)):=measurable_id.prodMk measurable_id
    rw [Measure.map_apply hD hE]
    simp [E]
  have hm:q univ=m:=rfl
  have hr:r univ=m:=(genuine_residual_mass_eq μ ν).symm
  have hfin:m≠⊤:=measure_ne_top q univ
  have hR:(m⁻¹ • q.prod r) E≤m := by
    calc
      _≤(m⁻¹ • q.prod r) univ:=measure_mono (subset_univ _)
      _=m:=by
        rw [Measure.smul_apply]
        change m⁻¹*(q.prod r) univ=m
        rw [←Set.univ_prod_univ,Measure.prod_prod,hm,hr]
        by_cases hm0:m=0
        · simp [hm0]
        · rw [←mul_assoc,ENNReal.inv_mul_cancel hm0 hfin,one_mul]
  unfold actualMaximalCoupling
  change 2*(Measure.map (fun y:Y=>(y,y)) cm+(m⁻¹ • q.prod r)) E≤_
  rw [Measure.add_apply,he,zero_add,genuine_residual_tv]
  exact mul_le_mul_right hR _

end Caloric.Actual
