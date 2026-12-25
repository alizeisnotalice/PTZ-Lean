import R407.ActualFiniteBlock
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 400000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (E:Set (RealMat d)) (hE:MeasurableSet E)
variable {I:Type*} [Fintype I] (ι:I↪Γ)

lemma actual_bicomm_sum_smul {J:Type*} (F:Finset J) (a:J→ℂ) (B:J→OrbitOp (Γ:=Γ) D)
    (hB:∀j∈F,B j∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    ∑j∈F,a j • B j∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  apply Set.mem_centralizer_iff.mpr
  intro T hT
  simp only [Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Set.mem_centralizer_iff.mp (hB j hj) T hT]

lemma finiteBlockOp_mem (A:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι A∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  unfold finiteBlockOp
  apply Set.mem_centralizer_iff.mpr
  intro T hT
  simp only [Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Set.mem_centralizer_iff.mp (localizedMatrixUnit_mem D hD E hE (ι i) (ι j)) T hT]

lemma finiteBlockOp_diagonal (b:I→ℝ) :
    finiteBlockOp D hD E hE ι (Matrix.diagonal (fun i=>(b i:ℂ)))=
      ∑i:I,(b i:ℂ) • orbitCornerProj D hD E hE (ι i) := by
  unfold finiteBlockOp
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
    rfl
  · intro j hj hji
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hji),zero_smul]
  · simp

lemma localizedTraceWeight_zero : localizedTraceWeight D hD (0:OrbitOp (Γ:=Γ) D)=0 := by
  simp [localizedTraceWeight]

lemma actual_trace_diagonal_sum (b:I→ℝ) (hb:∀i,0≤b i)
    (hED:E⊆D) (hEf:volume E<∞) :
    localizedTraceWeight D hD (finiteBlockOp D hD E hE ι (Matrix.diagonal (fun i=>(b i:ℂ)))) =
      (∑i:I,ENNReal.ofReal (b i))*volume E := by
  rw [finiteBlockOp_diagonal]
  rw [Finset.sum_mul]
  have hsum (F:Finset I):localizedTraceWeight D hD (∑i∈F,(b i:ℂ) • orbitCornerProj D hD E hE (ι i)) =
      ∑i∈F,ENNReal.ofReal (b i)*volume E := by
    let V:=fun i:I=>(b i:ℂ) • orbitCornerProj D hD E hE (ι i)
    have hMem (i:I):orbitCornerProj D hD E hE (ι i)∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      localizedMatrixUnit_mem D hD E hE (ι i) (ι i)
    have hPos (i:I):orbitNonnegative D (V i) := by
      intro v
      let P:=orbitCornerProj D hD E hE (ι i)
      have hP:=orbitCornerProj_projection D hD E hE (ι i)
      have hP2:star P*P=P:=by
        change star P*P=P
        rw [hP.2.star_eq]
        exact hP.1
      change 0≤Complex.re ⟪v,((b i:ℂ) • P) v⟫_ℂ
      rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul,←hP2,actual_square_inner]
      exact mul_nonneg (hb i) (sq_nonneg _)
    have hPosSum(F:Finset I):orbitNonnegative D (∑i∈F,V i) := by
      intro x
      simp only [ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
      exact Finset.sum_nonneg (fun i hi=>hPos i x)
    change localizedTraceWeight D hD (∑i∈F,V i)=_
    induction F using Finset.induction_on with
    | empty => simp [localizedTraceWeight_zero]
    | @insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      have hVi:V i∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
        apply Set.mem_centralizer_iff.mpr
        intro T hT
        unfold V
        rw [mul_smul_comm,smul_mul_assoc,Set.mem_centralizer_iff.mp (hMem i) T hT]
      rw [localizedTraceWeight_add D hD _ _ hVi
        (actual_bicomm_sum_smul D hD F (fun j=>(b j:ℂ)) (fun j=>orbitCornerProj D hD E hE (ι j)) (fun j _=>hMem j))
        (hPos i) (hPosSum F),ih]
      unfold V
      rw [actual_real_smul_trace D hD (b i) (hb i),localizedTraceWeight_corner D hD E hE hED hEf]
  exact hsum Finset.univ

/-- Functional calculus genuinely intertwines through the matrix unit
embedding, for arbitrary continuous real functions vanishing at zero. -/
lemma finiteBlockOp_cfc (A:Matrix I I ℂ) (hA:IsSelfAdjoint A) (f:ℝ→ℝ)
    (hf:Continuous f) (hf0:f 0=0) :
    finiteBlockOp D hD E hE ι (cfc f A)=cfc f (finiteBlockOp D hD E hE ι A) := by
  let φ:=finiteBlockHom D hD E hE ι
  let L:Matrix I I ℂ →ₗ[ℂ] OrbitOp (Γ:=Γ) D :=
    {toFun:=φ, map_add':=fun A B=>map_add φ A B, map_smul':=fun c A=>map_smul φ c A}
  have hφ:Continuous φ:=L.continuous_of_finiteDimensional
  have hφA:IsSelfAdjoint (φ A):=hA.map φ
  have hh:=φ.map_cfcₙ f A hf.continuousOn hf0 hφ hA hφA
  rw [cfcₙ_eq_cfc hf.continuousOn hf0,cfcₙ_eq_cfc hf.continuousOn hf0] at hh
  exact hh

include ρ hDX hU hdis in
/-- Genuine all-p trace of the p/2 functional calculus of the square of a
single finite spatial matrix block (unnormalized trace). This is an actual
operator equality, not just the abstract finite matrix formula. -/
theorem finiteBlock_actual_trace_pow (A:Matrix I I ℂ) {p:ℝ} (hp:0<p)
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
  rw [←h1,localizedTraceWeight_tracial ρ D hD hDX hU hdis W hW,h2]
  change localizedTraceWeight D hD (finiteBlockOp D hD E hE ι (Matrix.diagonal (fun i=>(b i:ℂ))))=_
  rw [actual_trace_diagonal_sum D hD E hE ι b hb hED hEf,ENNReal.ofReal_sum_of_nonneg (fun i _=>hb i)]

end
end R407
