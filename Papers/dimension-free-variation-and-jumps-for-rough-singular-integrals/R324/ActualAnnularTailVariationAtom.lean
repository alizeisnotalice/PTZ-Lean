import R324.ActualLocalizedTailVariationL2
import R324.ActualAnnularTailJumpAtom
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_summed_offset_tail_variation_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S H:Finset ℤ)(hH:H.Nonempty)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>∑h∈H,localizedTailOperator K S h (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*offsetSumBudget m A J)^2):=by
  let w:H→ℝ:=fun h=>variationScale q*6000*offsetCost m A h*J
  have hw:∀h:H,0<w h:=fun h=>mul_pos (mul_pos (mul_pos (variationScale_pos q) (by norm_num)) (offsetCost_pos m hA _)) hJ
  have hW:0<∑h:H,w h:=Finset.sum_pos (fun h _=>hw h) (by simpa using hH)
  have h:=actual_finite_weighted_sum_variation_L2 volume
    (fun (h:H) x i=>localizedTailOperator K S h.1 (l i) f x)
    (fun h i=>(hf.localizedTail hmK hK S h.1 (l i)).continuous.measurable)
    w hw (show 1≤q by linarith) hW rfl
    (fun h=>by rw [←ENNReal.ofReal_pow (hw h).le];exact actual_localized_tail_variation_L2 hmK hK hZero m hA hLA hAtom S h.1 l hl hq hf hJ hBudget)
  have he:∀x i,(∑h:H,localizedTailOperator K S h.1 (l i) f x)=∑h∈H,localizedTailOperator K S h (l i) f x:=by
    intro x i
    exact Finset.sum_attach H (fun h:ℤ=>localizedTailOperator K S h (l i) f x)
  simp_rw [he] at h
  rw [←ENNReal.ofReal_pow hW.le] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hW.le ?_ 2))
  unfold w offsetSumBudget offsetCost
  calc
    _=variationScale q*6000*A*J*∑h∈H,(offsetFactor m h).toReal:=by
      rw [Finset.mul_sum,←(Finset.sum_attach H (fun h:ℤ=>variationScale q*6000*A*J*(offsetFactor m h).toReal))]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _≤_:= (mul_le_mul_of_nonneg_left (offsetFactor_real_sum m H) (by have h:=variationScale_pos q;positivity)).trans_eq (by ring)

theorem actual_annular_tail_variation_atom_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>annularTail K S (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*offsetSumBudget m A J)^2):=by
  exact actual_finite_variation_L2_ae_limit volume
    (fun n x i=>summedOffsetTail K S (l i) n f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.summedOffsetTail hmK hK S (l i) n).continuous.measurable)
    (by linarith:0<q)
    (Eventually.of_forall fun x i=>actual_summedOffset_tendsto hmK hK hZero S (l i) hf x) _
    (fun n=>actual_summed_offset_tail_variation_L2 hmK hK hZero m hA hLA hAtom S
      (centeredOffsets n) (centeredOffsets_nonempty n) l hl hq hf hJ hBudget)
end
end R324
