import R407.ActualVolume
namespace R407
open MeasureTheory Matrix Set
open scoped ENNReal NNReal
noncomputable section

def transposition (d : ℕ) : RealMat d ≃ₗ[ℝ] RealMat d where
  toFun A i j := A j i
  invFun A i j := A j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma transpose_map_volume (d : ℕ) : MeasurePreserving
    (fun A : RealMat d => fun i j => A j i) volume volume := by
  letI : (volume : Measure (RealMat d)).IsAddHaarMeasure := by
    change (volume : Measure (Fin d → Fin d → ℝ)).IsAddHaarMeasure
    rw [volume_pi]
    letI : (volume : Measure (Fin d → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    infer_instance
  let L := (transposition d).toContinuousLinearEquiv
  have hfun : (L : RealMat d → RealMat d) = fun A i j => A j i := rfl
  let ν : Measure (RealMat d) := Measure.map (fun A : RealMat d => L A) (volume : Measure (RealMat d))
  haveI : ν.IsAddHaarMeasure := L.isAddHaarMeasure_map (volume : Measure (RealMat d))
  have hν := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure (RealMat d))
  have hmeas : Measurable (L : RealMat d → RealMat d) := L.continuous.measurable
  let Q := Metric.closedBall (0:RealMat d) 1
  have hQ : L ⁻¹' Q = Q := by
    ext A
    simp only [Q,mem_preimage,Metric.mem_closedBall,dist_pi_le_iff (by norm_num : (0:ℝ)≤1)]
    change (∀ i j, dist (A j i) 0≤1) ↔ (∀ i j,dist (A i j) 0≤1)
    exact ⟨fun h i j=>h j i,fun h i j=>h j i⟩
  have hQm : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  have hνQ : ν Q = volume Q := by
    rw [show ν = Measure.map L volume by rfl,Measure.map_apply hmeas hQm,hQ]
  have hf := congrArg (fun μ : Measure (RealMat d) => μ Q) hν
  change ν Q = ((ν.addHaarScalarFactor volume : ℝ≥0) : ℝ≥0∞) * volume Q at hf
  rw [hνQ] at hf
  have hp : 0 < (volume : Measure (RealMat d)) Q := Metric.measure_closedBall_pos (volume : Measure (RealMat d)) (0:RealMat d) (by norm_num : (0:ℝ)<1)
  have ht : (volume : Measure (RealMat d)) Q < ∞ := measure_closedBall_lt_top
  have hc : ((ν.addHaarScalarFactor volume : ℝ≥0) : ℝ≥0∞)=1 := by
    have h := congrArg (fun x : ℝ≥0∞ => x*(volume Q)⁻¹) hf
    simpa [mul_assoc,hp.ne',ht.ne,ENNReal.mul_inv_cancel] using h.symm
  have hce : ν.addHaarScalarFactor volume = 1 := by exact_mod_cast hc
  rw [hce,one_smul] at hν
  exact ⟨by simpa [hfun] using hmeas,by simpa [ν,hfun] using hν⟩

lemma vector_mul_volume {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det=1) :
    MeasurePreserving (fun x : Fin d → ℝ => A.mulVec x) volume volume := by
  have h : A.det≠0 := by simp [hA]
  refine ⟨?_,?_⟩
  · exact (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  · change Measure.map (Matrix.toLin' A) volume = volume
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi h,hA]
    simp

lemma right_mul_volume {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det=1) :
    MeasurePreserving (fun B : RealMat d => fun i j => rmatMul B A i j) volume volume := by
  have hT := vector_mul_volume Aᵀ (by rwa [Matrix.det_transpose])
  have h := measurePreserving_pi (fun _ : Fin d => (volume : Measure (Fin d → ℝ)))
    (fun _ : Fin d => volume) (fun _ => hT)
  have he : (fun B : RealMat d => fun i => Aᵀ.mulVec (B i)) =
      fun B : RealMat d => fun i j => rmatMul B A i j := by
    funext B i j
    change ∑ k : Fin d,A k j * B i k = ∑ k : Fin d,B i k * A k j
    simp [mul_comm]
  simpa only [← volume_pi,he] using h

lemma left_mul_volume {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det=1) :
    MeasurePreserving (fun B : RealMat d => fun i j => rmatMul A B i j) volume volume := by
  have h := (transpose_map_volume d).comp
    ((right_mul_volume Aᵀ (by rwa [Matrix.det_transpose])).comp (transpose_map_volume d))
  have he : ((fun B : RealMat d => fun i j => B j i) ∘
      (fun B : RealMat d => fun i j => rmatMul B Aᵀ i j) ∘
      (fun B : RealMat d => fun i j => B j i)) =
      (fun B : RealMat d => fun i j => rmatMul A B i j) := by
    funext B i j
    change ∑ k : Fin d,B k j*A i k=∑ k : Fin d,A i k*B k j
    simp [mul_comm]
  -- composition associates on the nose
  exact he ▸ h

theorem alphaAct_measurePreserving {d:ℕ} (A : SpecialLinearGroup (Fin d) ℝ) :
    MeasurePreserving (fun B : RealMat d => fun i j => alphaAct A B i j) volume volume :=
  left_mul_volume A.val A.prop

theorem betaAct_measurePreserving {d:ℕ} (A : SpecialLinearGroup (Fin d) ℝ) :
    MeasurePreserving (fun B : RealMat d => fun i j => betaAct A B i j) volume volume :=
  left_mul_volume ((A⁻¹).valᵀ) (by rw [Matrix.det_transpose]; exact (A⁻¹).prop)

end
end R407
