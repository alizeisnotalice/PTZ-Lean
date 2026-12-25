import R407.ActualRegular
import R493.FourierCore

namespace R407
open MeasureTheory Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

def flattenMat (d:ℕ) : RealMat d ≃ₗ[ℝ] (Fin (d*d) → ℝ) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun a i j := a (finProdFinEquiv (i,j))
  left_inv A := by funext i j; simp
  right_inv a := by
    funext k; change a (finProdFinEquiv (finProdFinEquiv.symm k))=a k
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flattenMat_volume (d:ℕ) :
    MeasurePreserving (flattenMat d) volume volume := by
  letI : (volume : Measure (RealMat d)).IsAddHaarMeasure := by
    change (volume : Measure (Fin d → Fin d → ℝ)).IsAddHaarMeasure
    rw [volume_pi]
    letI : (volume : Measure (Fin d → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    infer_instance
  letI : (volume : Measure (Fin (d*d) → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
  let L := (flattenMat d).toContinuousLinearEquiv
  let ν : Measure (Fin (d*d) → ℝ) := Measure.map L (volume : Measure (RealMat d))
  haveI : ν.IsAddHaarMeasure := L.isAddHaarMeasure_map _
  have hν := Measure.isAddLeftInvariant_eq_smul ν volume
  let Q := Metric.closedBall (0:Fin (d*d) → ℝ) 1
  let P := Metric.closedBall (0:RealMat d) 1
  have hQ : L ⁻¹' Q=P := by
    ext A
    simp only [Q,P,mem_preimage,Metric.mem_closedBall,dist_pi_le_iff (by norm_num:(0:ℝ) ≤ 1)]
    change (∀ k:Fin (d*d),dist (A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) 0 ≤ 1) ↔ (∀i j,dist (A i j) 0 ≤ 1)
    exact ⟨fun h i j=>by simpa using h (finProdFinEquiv (i,j)),fun h k=>h _ _⟩
  have hPQ : (volume : Measure (RealMat d)) P = (volume : Measure (Fin (d*d) → ℝ)) Q := by
    dsimp [P,Q]
    rw [volume_pi_closedBall (0:RealMat d) (r:=1) (by norm_num)]
    simp only [Pi.zero_apply]
    simp_rw [volume_pi_closedBall (0:Fin d → ℝ) (r:=1) (by norm_num),Pi.zero_apply]
    rw [volume_pi_closedBall (0:Fin (d*d) → ℝ) (r:=1) (by norm_num)]
    simp [←pow_mul]
  have hνQ : ν Q=volume Q := by
    change Measure.map L volume Q=_
    rw [Measure.map_apply L.continuous.measurable Metric.isClosed_closedBall.measurableSet,hQ,hPQ]
  have hF := congrArg (fun μ:Measure (Fin (d*d) → ℝ)=>μ Q) hν
  change ν Q=((ν.addHaarScalarFactor volume:ℝ≥0):ℝ≥0∞)*volume Q at hF
  rw [hνQ] at hF
  have hp : 0<(volume : Measure (Fin (d*d) → ℝ)) Q := Metric.measure_closedBall_pos volume _ (by norm_num)
  have ht : (volume : Measure (Fin (d*d) → ℝ)) Q<∞ := measure_closedBall_lt_top
  have hc : ((ν.addHaarScalarFactor volume:ℝ≥0):ℝ≥0∞)=1 := by
    have h:=congrArg (fun x:ℝ≥0∞=>x*(volume Q)⁻¹) hF
    simpa [mul_assoc,hp.ne',ht.ne,ENNReal.mul_inv_cancel] using h.symm
  have hce : ν.addHaarScalarFactor volume=1 := by exact_mod_cast hc
  rw [hce,one_smul] at hν
  exact ⟨L.continuous.measurable,hν⟩

def matEuclidean (d:ℕ) : RealMat d ≃ₗ[ℝ] R493.DVec (d*d) :=
  (flattenMat d).trans (WithLp.linearEquiv 2 ℝ (Fin (d*d) → ℝ)).symm

lemma matEuclidean_measurePreserving (d:ℕ) :
    MeasurePreserving (matEuclidean d) volume volume :=
  (PiLp.volume_preserving_equiv_symm (Fin (d*d))).comp (flattenMat_volume d)

lemma matEuclidean_inner {d:ℕ} (x y:RealMat d) :
    ⟪matEuclidean d x, matEuclidean d y⟫ = matPairing x y := by
  rw [PiLp.inner_apply]
  change (∑ k:Fin (d*d),inner ℝ (x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))=_
  simp only [RCLike.inner_apply,star_trivial]
  rw [← finProdFinEquiv.sum_comp]
  unfold matPairing Matrix.trace
  rw [Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Equiv.symm_apply_apply,starRingEnd_apply,star_trivial]
  ring

end
end R407
