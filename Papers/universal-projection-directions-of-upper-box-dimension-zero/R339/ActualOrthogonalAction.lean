import R339.ActualGrassmannChart
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric Matrix
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def spatialReindex {k m:ℕ}(x:Param (k+m)):Fin k⊕Fin m→ℝ:=fun i=>x (finSumFinEquiv i)
def spatialUnindex {k m:ℕ}(x:Fin k⊕Fin m→ℝ):Param (k+m):=fun i=>x (finSumFinEquiv.symm i)
lemma spatialReindex_left {k m:ℕ}(x:Param (k+m)):spatialUnindex (spatialReindex (k:=k) (m:=m) x)=x:=by
  ext i;simp [spatialReindex,spatialUnindex]
lemma spatialReindex_right {k m:ℕ}(x:Fin k⊕Fin m→ℝ):spatialReindex (spatialUnindex x)=x:=by
  ext i;simp [spatialReindex,spatialUnindex]
lemma coordinateProjection_eq_mulVec {k m:ℕ}(θ:Param (k*m))(x:Param (k+m)):
    coordinateProjection θ x=(R339.chartMatrix (parameterMatrix θ)).mulVec (spatialReindex x):=by
  ext i
  simp only [coordinateProjection,R339.chartMatrix,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,parameterMatrix,Matrix.one_apply,spatialReindex]
  congr 1
  · simp [Finset.sum_ite_eq']

def inverseTargetChart {k m:ℕ}(θ:Param (k*m))(y:Param k):Param (k+m):=
  spatialUnindex (((R339.chartMatrix (parameterMatrix θ))ᵀ*(R339.gramMatrix (parameterMatrix θ))⁻¹).mulVec y)

lemma inverseTargetChart_left {k m:ℕ}(θ:Param (k*m))(y:Param k):
    coordinateProjection θ (inverseTargetChart θ y)=y:=by
  rw [coordinateProjection_eq_mulVec,inverseTargetChart,spatialReindex_right,Matrix.mulVec_mulVec,
    ←Matrix.mul_assoc,R339.chartMatrix_mul_transpose,Matrix.mul_nonsing_inv]
  · exact Matrix.one_mulVec _
  · exact (Matrix.isUnit_iff_isUnit_det _).mp (R339.isUnit_gramMatrix _)
lemma inverseTarget_lipschitz {k m:ℕ}(θ:Param (k*m)):∃K:ℝ≥0,LipschitzWith K (inverseTargetChart θ):=by
  let A:Matrix (Fin k⊕Fin m) (Fin k) ℝ:=(R339.chartMatrix (parameterMatrix θ))ᵀ*(R339.gramMatrix (parameterMatrix θ))⁻¹
  let L:Param k→ₗ[ℝ] Param (k+m):={
    toFun:=inverseTargetChart θ
    map_add':=by intro x y;ext i; simp [inverseTargetChart,spatialUnindex,Matrix.mulVec_add]
    map_smul':=by intro c x;ext i;simp [inverseTargetChart,spatialUnindex,Matrix.mulVec_smul]}
  exact ⟨‖L.toContinuousLinearMap‖₊,L.toContinuousLinearMap.lipschitz⟩

def orthogonalAction {k m:ℕ}(p:Param ((k+m)*(k+m)))(x:Param (k+m)):Param (k+m):=
    spatialUnindex ((matrixOfFlat (k:=k) (m:=m) p).mulVec (spatialReindex x))
lemma orthogonalAction_chart {k m:ℕ}(θ:Param (k*m)):
    orthogonalAction (k:=k) (m:=m) (grassmannChart θ)=inverseTargetChart θ∘coordinateProjection θ:=by
  funext x
  rw [orthogonalAction,matrixOfFlat_chart,Function.comp_apply,inverseTargetChart,
    coordinateProjection_eq_mulVec,Matrix.mulVec_mulVec,R339.orthoProj]

lemma orthogonalAction_lipschitz {k m:ℕ}(p:Param ((k+m)*(k+m))):∃K:ℝ≥0,LipschitzWith K (orthogonalAction (k:=k) (m:=m) p):=by
  let L:Param (k+m)→ₗ[ℝ] Param (k+m):={
    toFun:=orthogonalAction p
    map_add':=by
      intro x y
      have he:spatialReindex (k:=k) (m:=m) (x+y)=spatialReindex x+spatialReindex y:=rfl
      ext i
      simp [orthogonalAction,spatialUnindex,he,Matrix.mulVec_add]
    map_smul':=by
      intro c x
      have he:spatialReindex (k:=k) (m:=m) (c•x)=c•spatialReindex x:=rfl
      ext i
      simp [orthogonalAction,spatialUnindex,he,Matrix.mulVec_smul]}
  exact ⟨‖L.toContinuousLinearMap‖₊,L.toContinuousLinearMap.lipschitz⟩

/-- Matrix representation is the orthogonal projection onto its
range. Symmetry and idempotence give the exact Pythagorean
orthogonality identity in the ordinary Euclidean dot product. -/
theorem orthogonalAction_orthogonality {k m:ℕ}(p:Param ((k+m)*(k+m)))
    (hp:p∈GrassmannMatrices k m)(x y:Param (k+m)):
    dotProduct (spatialReindex (x-orthogonalAction p x))
      (spatialReindex (orthogonalAction p y))=0:=by
  let A:=matrixOfFlat (k:=k) (m:=m) p
  let X:=spatialReindex (k:=k) (m:=m) x
  let Y:=spatialReindex (k:=k) (m:=m) y
  have hs:Aᵀ=A:=hp.1
  have hi:A*A=A:=hp.2.1
  have hX:spatialReindex (x-orthogonalAction p x)=X-A.mulVec X:=by
    ext i
    simp [spatialReindex,orthogonalAction,spatialUnindex,X,A]
  have hY:spatialReindex (orthogonalAction p y)=A.mulVec Y:=by
    rw [orthogonalAction,spatialReindex_right]
  rw [hX,hY,sub_dotProduct,dotProduct_mulVec,dotProduct_mulVec,Matrix.vecMul_mulVec,hs,hi,sub_self]

lemma actual_orthogonal_set_dim_eq {k m:ℕ}(θ:Param (k*m))(E:Set (Param (k+m))):
    dimH (orthogonalAction (k:=k) (m:=m) (grassmannChart θ) '' E)=dimH (coordinateProjection θ '' E):=by
  rw [orthogonalAction_chart,Set.image_comp]
  have hA:∃K:ℝ≥0,LipschitzWith K (coordinateProjection θ):=coordinateProjection_lipschitz θ
  have hB:=inverseTarget_lipschitz θ
  apply le_antisymm (hB.choose_spec.dimH_image_le _)
  have H:=hA.choose_spec.dimH_image_le (inverseTargetChart θ '' (coordinateProjection θ '' E))
  rw [←Set.image_comp,show coordinateProjection θ∘inverseTargetChart θ=id from funext (inverseTargetChart_left θ),Set.image_id] at H
  exact H

lemma actual_orthogonal_measure_dim_eq {k m:ℕ}(θ:Param (k*m))(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (hσ:0<σ univ):
    lowerMeasureDim (σ.map (orthogonalAction (k:=k) (m:=m) (grassmannChart θ)))=
      lowerMeasureDim (σ.map (coordinateProjection θ)):=by
  let A:=coordinateProjection θ
  let B:=inverseTargetChart θ
  have hA:=coordinateProjection_lipschitz θ
  have hB:=inverseTarget_lipschitz θ
  have hAm:Measurable A:=hA.choose_spec.continuous.measurable
  have hBm:Measurable B:=hB.choose_spec.continuous.measurable
  rw [orthogonalAction_chart,←Measure.map_map hBm hAm]
  let τ:=σ.map A
  have hτ:0<τ univ:=by unfold τ; rwa [Measure.map_apply hAm MeasurableSet.univ,preimage_univ]
  have hτB:0<τ.map B univ:=by rwa [Measure.map_apply hBm MeasurableSet.univ,preimage_univ]
  apply le_antisymm ((lowerMeasureDim_nonzero_map_le τ hτ B hB.choose_spec).trans (min_le_right _ _))
  have H:lowerMeasureDim ((τ.map B).map A)≤ lowerMeasureDim (τ.map B):=
    (lowerMeasureDim_nonzero_map_le (τ.map B) hτB A hA.choose_spec).trans (min_le_right _ _)
  rw [Measure.map_map hAm hBm,show A∘B=id from funext (inverseTargetChart_left θ),Measure.map_id] at H
  exact H
end
end R339.Actual
