import R324.ActualLocalizedJumpL2
import R324.ActualFiniteWeightedSumJump
import R324.ActualAngularAtomBudget
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma offsetFactor_real_sum (m:ℕ)(S:Finset ℤ):
    ∑h∈S,(offsetFactor m h).toReal≤2+3*(m:ℝ)+annularGeom.toReal:=by
  have h:=offsetFactor_sum m S
  have h1:(∑h∈S,offsetFactor m h)≠⊤:=ENNReal.sum_ne_top.mpr (fun h _=>offsetFactor_finite m h)
  change ∑h∈S,offsetFactor m h≤2+((3*m:ℕ):ℝ≥0∞)+annularGeom at h
  have hNat:(((3*m:ℕ):ℝ≥0∞))≠⊤:=ENNReal.natCast_ne_top _
  have hAdd:(2+((3*m:ℕ):ℝ≥0∞))≠⊤:=ENNReal.add_ne_top.mpr ⟨by norm_num,hNat⟩
  have h2:(2+((3*m:ℕ):ℝ≥0∞)+annularGeom)≠⊤:=ENNReal.add_ne_top.mpr ⟨hAdd,annularGeom_ne_top⟩
  have hh:=ENNReal.toReal_mono h2 h
  rw [ENNReal.toReal_sum (fun h _=>offsetFactor_finite m h),ENNReal.toReal_add hAdd annularGeom_ne_top,
    ENNReal.toReal_add (by norm_num) hNat] at hh
  simpa using hh

def offsetSumBudget (m:ℕ)(A J:ℝ):ℝ:=6000*A*J*(2+3*(m:ℝ)+annularGeom.toReal)

theorem actual_summed_offset_tail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S H:Finset ℤ)(hH:H.Nonempty)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>∑h∈H,localizedTailOperator K S h (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(offsetSumBudget m A J)^2):=by
  let w:H→ℝ:=fun h=>6000*offsetCost m A h*J
  have hw:∀h:H,0<w h:=fun h=>mul_pos (mul_pos (by norm_num) (offsetCost_pos m hA _)) hJ
  have hW:0<∑h:H,w h:=Finset.sum_pos (fun h _=>hw h) (by simpa using hH)
  have h:=actual_finite_weighted_sum_jump_L2 volume
    (fun (h:H) x i=>localizedTailOperator K S h.1 (l i) f x)
    (fun h i=>(hf.localizedTail hmK hK S h.1 (l i)).continuous.measurable)
    w hw hW rfl hlam
    (fun h u hu=>actual_localized_tail_jump_L2 hmK hK hZero m hA hLA hAtom S h.1 l hl hf hJ hu hBudget)
  have he:∀x i,(∑h:H,localizedTailOperator K S h.1 (l i) f x)=∑h∈H,localizedTailOperator K S h (l i) f x:=by
    intro x i
    exact Finset.sum_attach H (fun h:ℤ=>localizedTailOperator K S h (l i) f x)
  simp_rw [he] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le ?_ 2) (by norm_num)))
  unfold w offsetSumBudget offsetCost
  calc
    _=6000*A*J*∑h∈H,(offsetFactor m h).toReal:=by
      rw [Finset.mul_sum,←(Finset.sum_attach H (fun h:ℤ=>6000*A*J*(offsetFactor m h).toReal))]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _≤_:=mul_le_mul_of_nonneg_left (offsetFactor_real_sum m H) (by positivity)
end
end R324
