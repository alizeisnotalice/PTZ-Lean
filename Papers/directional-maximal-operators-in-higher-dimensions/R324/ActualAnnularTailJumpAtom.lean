import R324.ActualOffsetExhaustion
import R324.ActualJumpPointwiseLimit
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- Genuine rough annular long jump L² with logarithmic atomic cost
for the full frequency offset sum. Arbitrary finite dyadic annulus
set and finite strictly increasing (not necessarily consecutive) samples. -/
theorem actual_annular_tail_jump_atom_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail K S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(offsetSumBudget m A J)^2):=by
  exact actual_jump_L2_pointwise_limit volume
    (fun n x i=>summedOffsetTail K S (l i) n f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.summedOffsetTail hmK hK S (l i) n).continuous.measurable)
    (fun x i=>actual_summedOffset_tendsto hmK hK hZero S (l i) hf x) hlam _
    (fun n=>actual_summed_offset_tail_jump_L2 hmK hK hZero m hA hLA hAtom S
      (centeredOffsets n) (centeredOffsets_nonempty n) l hl hf hJ hlam hBudget)
end
end R324
