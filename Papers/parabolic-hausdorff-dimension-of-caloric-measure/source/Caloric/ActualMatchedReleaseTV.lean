import Caloric.ActualMatchedReleaseBudget

/-! True TV of two terminal laws with a common matched submeasure.
The loss is charged only to the unmodified reference visit law,
not both independently evolving chains. This generic helper will
be instantiated by actual static-hit and actual renewal kernels. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function

variable {S Y X Z:Type*}[MeasurableSpace S][MeasurableSpace Y][MeasurableSpace X][MeasurableSpace Z]

lemma actual_common_submeasure_tv (μ ν C:Measure Y)[IsFiniteMeasure μ][IsFiniteMeasure ν][IsFiniteMeasure C]
    (hμ:C≤μ)(hν:C≤ν){L:ℝ≥0∞}(hC:C univ+L=1)(hm:μ univ≤1)(hn:ν univ≤1):
    signedMeasureTV μ ν≤2*L:=by
  have hFin:C univ≠⊤:=measure_ne_top _ _
  have hL:1-C univ=L:=by rw [←hC,ENNReal.add_sub_cancel_left hFin]
  have hm':μ=C+(μ-C):=by rw [add_comm,Measure.sub_add_cancel_of_le hμ]
  have hn':ν=C+(ν-C):=by rw [add_comm,Measure.sub_add_cancel_of_le hν]
  apply (actual_common_part_tv_bound hm' hn').trans
  rw [Measure.sub_apply MeasurableSet.univ hμ,Measure.sub_apply MeasurableSet.univ hν,two_mul]
  exact add_le_add ((tsub_le_tsub_right hm _).trans_eq hL) ((tsub_le_tsub_right hn _).trans_eq hL)

/-- Exact finite-then-infinite matched-trajectory perturbation
principle. K and T are the *same* common-state kernel's two gates.
The real output mark is common on the terminal gate. The bound
uses only the physical reference occupancy and an actual loss cost. -/
theorem actual_matched_regenerative_tv
    (p:S→X)(hp:Measurable p)(q:S→Z)(hq:Measurable q)
    (K:Kernel S S)(T:Kernel S Y)(R:Kernel X X)(U:Kernel X Y)(R':Kernel Z Z)(U':Kernel Z Y)
    (μ:Measure S)[IsProbabilityMeasure μ](ν:Measure X)(ν':Measure Z)
    (hR:∀s,Measure.map p (K s)≤R (p s))(hU:∀s,T s≤U (p s))
    (hR':∀s,Measure.map q (K s)≤R' (q s))(hU':∀s,T s≤U' (q s))
    (hμ:Measure.map p μ≤ν)(hμ':Measure.map q μ≤ν')
    (hK:∀s,K s univ+T s univ≤1)(hDecay:∀s,K s univ≤1/7)
    (hMass:(Measure.sum (fun n:ℕ=>(iterateSubkernel R ν n).bind U)) univ≤1)
    (hMass':(Measure.sum (fun n:ℕ=>(iterateSubkernel R' ν' n).bind U')) univ≤1)
    {cost:X→ℝ≥0∞}(hCost:Measurable cost)(hLoss:∀n:ℕ,∀ᵐs∂iterateSubkernel K μ n,matchedReleaseLoss K T s≤cost (p s)):
    @signedMeasureTV Y _ (Measure.sum (fun n:ℕ=>(iterateSubkernel R ν n).bind U))
      (Measure.sum (fun n:ℕ=>(iterateSubkernel R' ν' n).bind U'))
      ⟨hMass.trans_lt (by norm_num)⟩ ⟨hMass'.trans_lt (by norm_num)⟩≤
      2*(∑'n:ℕ,∫⁻x,cost x∂iterateSubkernel R ν n):=by
  let M:=matchedReleaseCommonOutput K T μ
  let A:=Measure.sum (fun n:ℕ=>(iterateSubkernel R ν n).bind U)
  let B:=Measure.sum (fun n:ℕ=>(iterateSubkernel R' ν' n).bind U')
  let L:ℝ≥0∞:=∑'n:ℕ,∫⁻s,matchedReleaseLoss K T s∂iterateSubkernel K μ n
  have hA:M≤A:=actual_matched_terminal_domination p hp K R T U hR hU hμ
  have hB:M≤B:=actual_matched_terminal_domination q hq K R' T U' hR' hU' hμ'
  have hM:M univ+L=1:=(actual_matchedRelease_infinite_mass K T hK hDecay μ).trans measure_univ
  letI:IsFiniteMeasure A:=⟨hMass.trans_lt (by norm_num)⟩
  letI:IsFiniteMeasure B:=⟨hMass'.trans_lt (by norm_num)⟩
  letI:IsFiniteMeasure M:=⟨(hA univ).trans_lt (measure_lt_top A _)⟩
  exact (actual_common_submeasure_tv A B M hA hB hM hMass hMass').trans
    (mul_le_mul_right (actual_matched_loss_domination p hp K R T hR hμ hCost hLoss) _)

end Caloric.Actual
