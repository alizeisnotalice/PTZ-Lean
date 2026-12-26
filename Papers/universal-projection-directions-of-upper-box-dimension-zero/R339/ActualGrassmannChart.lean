import R339.ActualLawTransfer
import R339.Grassmann
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric Matrix
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def SmoothMatrix {d:ℕ}{ι κ:Type*}(A:Param d→Matrix ι κ ℝ):Prop:=
  ∀i j,ContDiff ℝ 1 (fun θ=>A θ i j)
lemma smoothMatrix_mul {d:ℕ}{ι κ ξ:Type*}[Fintype κ]
    {A:Param d→Matrix ι κ ℝ}{B:Param d→Matrix κ ξ ℝ}(hA:SmoothMatrix A)(hB:SmoothMatrix B):
    SmoothMatrix (fun θ=>A θ*B θ):=by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (fun l _=>(hA i l).mul (hB l j))
lemma smoothMatrix_transpose {d:ℕ}{ι κ:Type*}{A:Param d→Matrix ι κ ℝ}(hA:SmoothMatrix A):
    SmoothMatrix (fun θ=>(A θ)ᵀ):=fun i j=>hA j i
lemma smoothMatrix_det {d:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]{A:Param d→Matrix ι ι ℝ}(hA:SmoothMatrix A):
    ContDiff ℝ 1 (fun θ=>(A θ).det):=by
  simp_rw [Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  simp only [Units.smul_def]
  exact ContDiff.const_smul _ (contDiff_prod (fun i _=>hA (σ i) i))
lemma smoothMatrix_adjugate {d:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]{A:Param d→Matrix ι ι ℝ}(hA:SmoothMatrix A):
    SmoothMatrix (fun θ=>(A θ).adjugate):=by
  intro i j
  simp_rw [Matrix.adjugate_apply]
  apply smoothMatrix_det
  intro p q
  simp only [Matrix.updateRow_apply]
  by_cases h:p=j
  · simp [h]
    exact contDiff_const
  · simp [h]
    exact hA p q
lemma smoothMatrix_inv {d:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]{A:Param d→Matrix ι ι ℝ}
    (hA:SmoothMatrix A)(hdet:∀θ,(A θ).det≠0):SmoothMatrix (fun θ=>(A θ)⁻¹):=by
  intro i j
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((smoothMatrix_det hA).inv hdet).mul (smoothMatrix_adjugate hA i j)

def parameterMatrix {k m:ℕ}(θ:Param (k*m)):Matrix (Fin k) (Fin m) ℝ:=fun i j=>paramEntry θ i j
lemma parameterMatrix_injective {k m:ℕ}:Function.Injective (parameterMatrix (k:=k) (m:=m)):=by
  intro θ φ h
  funext z
  let p:=finProdFinEquiv.symm z
  have H:=congrFun (congrFun h p.1) p.2
  change θ (finProdFinEquiv p)=φ (finProdFinEquiv p) at H
  rwa [Equiv.apply_symm_apply] at H
lemma parameterMatrix_smooth {k m:ℕ}:SmoothMatrix (parameterMatrix (k:=k) (m:=m)):=by
  intro i j
  unfold parameterMatrix paramEntry
  fun_prop
lemma chartMatrix_smooth {k m:ℕ}:SmoothMatrix (fun θ:Param (k*m)=>R339.chartMatrix (parameterMatrix θ)):=by
  intro i j
  cases j with
  | inl j => simp [R339.chartMatrix];fun_prop
  | inr j => exact parameterMatrix_smooth i j
lemma gramMatrix_smooth {k m:ℕ}:SmoothMatrix (fun θ:Param (k*m)=>R339.gramMatrix (parameterMatrix θ)):=by
  intro i j
  simp only [R339.gramMatrix,Matrix.add_apply]
  exact contDiff_const.add (smoothMatrix_mul parameterMatrix_smooth (smoothMatrix_transpose parameterMatrix_smooth) i j)
lemma orthoProj_smooth {k m:ℕ}:SmoothMatrix (fun θ:Param (k*m)=>R339.orthoProj (parameterMatrix θ)):=by
  unfold R339.orthoProj
  exact smoothMatrix_mul (smoothMatrix_mul (smoothMatrix_transpose chartMatrix_smooth)
    (smoothMatrix_inv gramMatrix_smooth (fun θ=>isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (R339.isUnit_gramMatrix _)))))
    chartMatrix_smooth

/-- Grassmannian chart in the standard orthogonal-projector matrix
realization, flattened into a real finite-dimensional coordinate
space. The matrix formulation is equivalent to the usual gap metric
(up to a finite-dimensional norm constant). -/
def grassmannChart {k m:ℕ}(θ:Param (k*m)):Param ((k+m)*(k+m)):=
  fun z=>R339.orthoProj (parameterMatrix θ)
    (finSumFinEquiv.symm (finProdFinEquiv.symm z).1) (finSumFinEquiv.symm (finProdFinEquiv.symm z).2)
def matrixOfFlat {k m:ℕ}(p:Param ((k+m)*(k+m))):Matrix (Fin k⊕Fin m) (Fin k⊕Fin m) ℝ:=
  fun i j=>p (finProdFinEquiv (finSumFinEquiv i,finSumFinEquiv j))
lemma matrixOfFlat_chart {k m:ℕ}(θ:Param (k*m)):
    matrixOfFlat (k:=k) (m:=m) (grassmannChart θ)=R339.orthoProj (parameterMatrix θ):=by
  ext i j
  simp [matrixOfFlat,grassmannChart]
lemma grassmannChart_injective {k m:ℕ}:Function.Injective (grassmannChart (k:=k) (m:=m)):=by
  intro θ φ h
  have H:=congrArg (matrixOfFlat (k:=k) (m:=m)) h
  rw [matrixOfFlat_chart,matrixOfFlat_chart] at H
  exact parameterMatrix_injective (R339.orthoProj_injective H)
lemma grassmannChart_contDiff {k m:ℕ}:ContDiff ℝ 1 (grassmannChart (k:=k) (m:=m)):=by
  apply contDiff_pi.mpr
  intro z
  exact orthoProj_smooth _ _
lemma unitCube_eq_Icc (D:ℕ):unitCube D=Set.Icc (0:Param D) 1:=by ext x;simp [unitCube,Pi.le_def,forall_and]
lemma grassmannChart_lipschitzOn {k m:ℕ}:∃K:ℝ≥0,LipschitzOnWith K (grassmannChart (k:=k) (m:=m)) (unitCube (k*m)):=by
  have hs:IsCompact (unitCube (k*m)):=by rw [unitCube_eq_Icc];exact isCompact_Icc
  have hC:Convex ℝ (unitCube (k*m)):=by rw [unitCube_eq_Icc];exact convex_Icc _ _
  have hf:=grassmannChart_contDiff (k:=k) (m:=m)
  have hcont:Continuous (fderiv ℝ (grassmannChart (k:=k) (m:=m))):=hf.continuous_fderiv le_rfl
  obtain ⟨K,hK⟩:=hs.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Real.toNNReal K,Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x hx=>hf.differentiable (by norm_num) x) ?_ hC⟩
  intro x hx
  exact_mod_cast ((hK x hx).trans (Real.le_coe_toNNReal K))
lemma orthoProj_rank {k m:ℕ}(θ:Matrix (Fin k) (Fin m) ℝ): (R339.orthoProj θ).rank=k:=by
  have hA:(R339.chartMatrix θ).rank=k:=by
    rw [←Matrix.rank_self_mul_transpose,R339.chartMatrix_mul_transpose,Matrix.rank_of_isUnit _ (R339.isUnit_gramMatrix _),Fintype.card_fin]
  apply le_antisymm
  · unfold R339.orthoProj
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_width _))
  · calc
      k=(R339.chartMatrix θ).rank:=hA.symm
      _=(R339.chartMatrix θ*R339.orthoProj θ).rank:=by rw [R339.chartMatrix_mul_orthoProj]
      _≤_:=Matrix.rank_mul_le_right _ _
def GrassmannMatrices (k m:ℕ):Set (Param ((k+m)*(k+m))):=
  {p| (matrixOfFlat (k:=k) (m:=m) p)ᵀ=matrixOfFlat p ∧
      matrixOfFlat (k:=k) (m:=m) p*matrixOfFlat p=matrixOfFlat p ∧
      (matrixOfFlat (k:=k) (m:=m) p).rank=k}
lemma grassmannChart_mem {k m:ℕ}(θ:Param (k*m)):grassmannChart θ∈GrassmannMatrices k m:=by
  simp only [GrassmannMatrices,mem_setOf_eq,matrixOfFlat_chart]
  exact ⟨R339.orthoProj_symmetric _,R339.orthoProj_idempotent _,orthoProj_rank _⟩
end
end R339.Actual
