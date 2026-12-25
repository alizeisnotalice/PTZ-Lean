import R17.PotentialAssembly
import R17.GridPacketPointwise

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialPacketConstant (d:ℕ) (B L R D:ℝ):ℝ≥0∞:=
  max ((potentialSizeMomentConstant d B R)^(1/potentialExponent d))
    ((potentialMomentConstant d B L R)^(1/potentialExponent d)*ENNReal.ofReal (Real.sqrt D))

/-- Uniform normalized potential estimate on every actual DensityError,
including scale-one residuals and genuinely cancelled smaller packets.
The dimensionless square-root factor is exactly the source cost. -/
theorem potentialError_Lp_cost {ψ β:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    (hm:Measurable β) {B R D T:ℝ}
    (hB:0≤B) (hR:0<R) (hD:0≤D) (hT:0≤T)
    (hψS:tsupport ψ⊆closedBall 0 R) (hψB:∀x,|ψ x|≤B)
    (hβS:Function.support β⊆closedBall 0 R) (hβB:∀y,|β y|≤T)
    (E:DensityError β D) (hd:1≤d) (i:Fin d):
    realMomentNorm (volume.restrict (closedBall (0:X d) R)) (potentialExponent d)
      (fun x=>∫y,potentialCoord ψ i x y*β y ∂volume)≤
      potentialPacketConstant d B (L:ℝ) R D*ENNReal.ofReal (errorCost E):=by
  let C:=potentialPacketConstant d B (L:ℝ) R D
  let p:=potentialExponent d
  by_cases he:E.scale<1
  · let S:=closedBall (0:X d) R∩closedBall E.anchor (D*E.scale)
    have hSm:MeasurableSet S:=measurableSet_closedBall.inter measurableSet_closedBall
    have hβS':Function.support β⊆S:=fun y hy=>⟨hβS hy,mem_closedBall.mpr (E.support_diameter y hy)⟩
    have hSb:S⊆closedBall 0 R:=inter_subset_left
    have hdiam:∀y∈S,‖y-E.anchor‖≤D*E.scale:=fun y hy=>by simpa [mem_closedBall,dist_eq_norm] using hy.2
    have H:=potentialCoord_pair_cancel_Lp hψ hm E.integrable (E.zero_mass he) hB hR hψS hψB
      hSm hβS' hSb hT hβB (mul_nonneg hD E.scale_pos.le) E.anchor hdiam hd i
    refine H.trans ?_
    rw [Real.sqrt_mul hD,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    unfold errorCost
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    simp only [←mul_assoc]
    exact mul_le_mul_right' (mul_le_mul_right' (le_max_right _ _) _) _
  · have heq:E.scale=1:=le_antisymm E.scale_le (le_of_not_gt he)
    have H:=potentialCoord_pair_size_Lp hψ.continuous.measurable hm E.integrable hB hR hψS hψB hβS hd i
    refine H.trans ?_
    unfold errorCost
    rw [heq,Real.sqrt_one,one_mul]
    exact mul_le_mul_right' (le_max_left _ _) _

/-- Finite packet assembly of the normalized local potential. All
coordinate scalar densities are literal derivatives of the given
smooth input on U, and the true packet witnesses supply the gain. -/
theorem potentialGrid_assembly {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {L:ℝ≥0} (hψ:LipschitzWith L ψ) (hψc:HasCompactSupport ψ) (hnorm:∫z,ψ z ∂volume=1)
    {B R D:ℝ} (hB:0≤B) (hR:0<R) (hD:0≤D)
    (hψS:tsupport ψ⊆closedBall 0 R) (hψB:∀x,|ψ x|≤B)
    {U:Set (X d)} (hU:Convex ℝ U) (hUm:MeasurableSet U)
    (hψU:Function.support ψ⊆U) (hUR:U⊆closedBall 0 R)
    {J:Type*} [Fintype J] (β:Fin d→J→X d→ℝ)
    (hm:∀i j,Measurable (β i j)) (hβS:∀i j,Function.support (β i j)⊆closedBall 0 R)
    (T:Fin d→J→ℝ) (hT:∀i j,0≤T i j) (hβB:∀i j y,|β i j y|≤T i j)
    (E:∀i j,DensityError (β i j) D)
    (hdec:∀y∈U,∀i,fderiv ℝ g y (EuclideanSpace.single i 1)=∑j,β i j y)
    (hd:1≤d):
    realMomentNorm (volume.restrict U) (potentialExponent d) (fun x=>g x-(∫z,ψ z*g z ∂volume))≤
      ∑i:Fin d,∑j,potentialPacketConstant d B (L:ℝ) R D*ENNReal.ofReal (errorCost (E i j)):=by
  exact potential_Lp_assembly hg hgc hψ.continuous hψc hnorm hU hUm hψU hB hR hψS hψB hUR
    β hm hβS T hT hβB hdec hd _
    (fun i j=>potentialError_Lp_cost hψ (hm i j) hB hR hD (hT i j) hψS hψB
      (hβS i j) (hβB i j) (E i j) hd i)

end
end R17
