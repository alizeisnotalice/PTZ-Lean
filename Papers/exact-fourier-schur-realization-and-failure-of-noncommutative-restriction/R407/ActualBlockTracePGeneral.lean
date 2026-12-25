import R407.ActualBlockTraceP
import R407.ActualTraceTracialGeneral
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 400000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E)
variable {I:Type*} [Fintype I] (ι:I↪Γ)
/-- Genuine all-p trace of the p/2 functional calculus of the square of a
single finite spatial matrix block (unnormalized trace). This is an actual
operator equality, not just the abstract finite matrix formula. -/
theorem finiteBlock_actual_trace_pow_general (A:Matrix I I ℂ) {p:ℝ} (hp:0<p)
    (hED:E⊆D) (hEf:volume E<∞) :
    localizedTraceWeight D hD
      (cfc (fun t:ℝ=>t^(p/2)) (star (finiteBlockOp D hD E hE ι A)*finiteBlockOp D hD E hE ι A))
      = ENNReal.ofReal (∑i:I,Real.rpow
        ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i) (p/2))*volume E := by
  let φ:=finiteBlockHom D hD E hE ι
  let B:=star A*A
  have hB:Matrix.PosSemidef B:=Matrix.posSemidef_conjTranspose_mul_self A
  let U:Matrix I I ℂ:=hB.1.eigenvectorUnitary
  let b:I→ℝ:=fun i=>Real.rpow (hB.1.eigenvalues i) (p/2)
  let C:Matrix I I ℂ:=Matrix.diagonal (fun i=>(Real.sqrt (b i):ℂ))
  have hb(i:I):0≤b i:=Real.rpow_nonneg (hB.eigenvalues_nonneg i) _
  have hφB:finiteBlockOp D hD E hE ι B=star (finiteBlockOp D hD E hE ι A)*finiteBlockOp D hD E hE ι A := by
    unfold B
    rw [finiteBlockOp_mul,finiteBlockOp_star]
  rw [←hφB,←finiteBlockOp_cfc D hD E hE ι B (show IsSelfAdjoint B from hB.1) (fun t:ℝ=>t^(p/2))
    (Real.continuous_rpow_const (by positivity)) (Real.zero_rpow (by positivity))]
  rw [hB.1.cfc_eq]
  change localizedTraceWeight D hD (φ (U*Matrix.diagonal (fun i=>(b i:ℂ))*star U))=_
  have hCs:star C=C:=by
    unfold C
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    apply congrArg Matrix.diagonal
    funext i
    simp
  have hC2:C*C=Matrix.diagonal (fun i=>(b i:ℂ)) := by
    unfold C
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (hb i)]
  have hUU:star U*U=1:=unitary.star_mul_self_of_mem (SetLike.coe_mem hB.1.eigenvectorUnitary)
  let W:=φ (C*star U)
  have hW:W∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    finiteBlockOp_mem D hD E hE ι _
  have h1:star W*W=φ (U*Matrix.diagonal (fun i=>(b i:ℂ))*star U) := by
    unfold W
    rw [←map_star,←map_mul,StarMul.star_mul,star_star,hCs]
    congr 1
    rw [mul_assoc U C (C*star U),←mul_assoc C C (star U),hC2,←mul_assoc]
  have h2:W*star W=φ (Matrix.diagonal (fun i=>(b i:ℂ))) := by
    unfold W
    rw [←map_star,←map_mul,StarMul.star_mul,star_star,hCs]
    congr 1
    rw [mul_assoc C (star U) (U*C),←mul_assoc (star U) U C,hUU,one_mul,hC2]
  rw [←h1,localizedTraceWeight_tracial_general D hD W hW,h2]
  change localizedTraceWeight D hD (finiteBlockOp D hD E hE ι (Matrix.diagonal (fun i=>(b i:ℂ))))=_
  rw [actual_trace_diagonal_sum D hD E hE ι b hb hED hEf,ENNReal.ofReal_sum_of_nonneg (fun i _=>hb i)]

end
end R407
