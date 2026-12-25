import R248.ActualBallAtomEndpointCore
import R248.ActualBallUpperTonelli
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

theorem ballActualRealBound_proved {d:ℕ} (hd:3≤d):BallActualRealBound d :=by
  letI:Fact (0<d):=⟨by omega⟩
  intro Q hQ hI hSq hB hSupp hMean
  exact ballReal_exterior_upper (by omega:2≤d) (by norm_num: (0:ℝ)≤100)
    (sphereD_integral_bound hd) hQ hI hSq hB hSupp hMean

theorem complex_ball_normalized_atom_exterior {d:ℕ} (hd:3≤d) (c:Space d) {r:ℝ} (hr:0<r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    ∫⁻ x in physicalBallExterior d,ENNReal.ofReal
       ‖∑ i,convolution (classicalKernel i) (affineScaled (atomRep (geometricRegion .ball c r) (A i)) c r) x‖≤
      ENNReal.ofReal (600*Real.sqrt (Real.log ((d:ℝ)+2))):=
  complex_ball_normalized_atom_exterior_receiver hd (ballActualRealBound_proved hd) c hr hA

theorem ballAtom_actual_exterior {d:ℕ} (hd:3≤d) (c:Space d) {r:ℝ} (hr:0<r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    ∫⁻ x in (geometricRegion .ball c (r*(1+1/(d:ℝ))))ᶜ,
      ENNReal.ofReal ‖rieszDivergence A x‖≤ENNReal.ofReal (600*Real.sqrt (Real.log ((d:ℝ)+2))):=
  ballAtom_actual_exterior_receiver hd (ballActualRealBound_proved hd) c hr hA

theorem ballAtom_actual_L1 {d:ℕ} (hd:3≤d) (c:Space d) {r:ℝ} (hr:0<r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    Integrable (rieszDivergence A:Space d→ℂ) ∧
      ∫ x,‖rieszDivergence A x‖≤602*Real.sqrt (Real.log ((d:ℝ)+2)):=
  ballAtom_actual_L1_receiver hd (ballActualRealBound_proved hd) c hr hA

theorem ball_truncated_vector_sharp_upper {d:ℕ} (hd:3≤d) (p:OscExponent):
    truncatedRieszVectorNorm d .ball p≤ENNReal.ofReal (602*Real.sqrt (Real.log ((d:ℝ)+2))):=
  ball_truncated_vector_sharp_upper_receiver hd (ballActualRealBound_proved hd) p

theorem ball_full_vector_sharp_upper {d:ℕ} (hd:3≤d) (p:OscExponent):
    fullRieszVectorNorm (by omega:0<d) .ball p≤ENNReal.ofReal (602*Real.sqrt (Real.log ((d:ℝ)+2))):=
  ball_full_vector_sharp_upper_receiver hd (ballActualRealBound_proved hd) p

#print axioms ballActualRealBound_proved
#print axioms ballAtom_actual_L1
#print axioms ball_full_vector_sharp_upper
end
end R248.Actual
