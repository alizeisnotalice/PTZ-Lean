import R17.ActualGridOscillation
import R17.ActualTotalErrorCharge
import R17.ActualGridMeshReverse

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

def coordinateLocalCharge {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):ℝ:=
  ∑i:Fin d,directionalLocalCharge hg hgc (EuclideanSpace.single i 1) hs M k S

lemma coordinateLocalCharge_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):
    0 ≤ coordinateLocalCharge hg hgc hs M k S:=
  sum_nonneg fun i _=>directionalLocalCharge_nonneg hg hgc _ hs M k S

theorem coordinatePacketCost_bound {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤s₀*(M:ℝ)):
    coordinatePacketCost hg hgc hs M k S ≤
      (d:ℝ)*(∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g))+
        coordinateLocalCharge hg hgc hs M k S:=by
  unfold coordinatePacketCost coordinateLocalCharge
  let A:=∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g)
  let C:=fun i:Fin d=>directionalLocalCharge hg hgc (EuclideanSpace.single i 1) hs M k S
  change _≤(d:ℝ)*A+∑i,C i
  have H:∀i:Fin d,(∑j:GridPacketIndex d M k,errorCost (localErrorWitness
      (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
      Measurable (fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)))
      (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false) j))≤A+C i:=by
    intro i
    refine (localPacketCost_sum (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable)
      (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false)).trans ?_
    have he:S.filter (fun q=>(fun _:LatticeIndex d M=>false) q=false)=S:=by ext q;simp
    rw [he]
    apply add_le_add_right
    unfold A
    apply sum_le_sum
    intro q _
    have H:=directionalResidual_norm_bound hg hgc (EuclideanSpace.single i 1) hs M k q hbox
    simpa [EuclideanSpace.norm_single] using H
  refine (sum_le_sum fun i _=>H i).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma coordinate_gradient_eq (g:X d→ℝ) (x:X d) (i:Fin d):
    gradient g x i=fderiv ℝ g x (EuclideanSpace.single i 1):=by
  rw [←gradient_directional_inner,InnerProductSpace.toDual_apply,EuclideanSpace.inner_single_left]
  simp

/-- Actual full gradient L1 convolution estimate in the true local
receiver, after summing its coordinate directional cancellation. -/
theorem grid_bump_gradient_L1 {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤s₀*(M:ℝ))
    {Q U:Set (X d)} (hQ:MeasurableSet Q)
    (hpart:∀y∈U,∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1)
    (hball:∀x∈Q,ball x (physicalScale s₀ k)⊆U):
    (∫⁻x in Q,ENNReal.ofReal ‖gradient (bumpAverage (physicalScale s₀ k) g) x‖ ∂volume)≤
      ENNReal.ofReal (actualBumpCostConstant d*
      ((d:ℝ)*(∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g))+coordinateLocalCharge hg hgc hs M k S)):=by
  let F:=bumpAverage (physicalScale s₀ k) g
  let a:=∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g)
  let D:=fun i:Fin d=>directionalLocalCharge hg hgc (EuclideanSpace.single i 1) hs M k S
  have ha:0 ≤ a:=sum_nonneg fun q _=>gridMass_nonneg _ _ _
  have hD:∀i,0 ≤ D i:=fun i=>directionalLocalCharge_nonneg hg hgc _ hs M k S
  have H:∀x,ENNReal.ofReal ‖gradient F x‖≤∑i:Fin d,ENNReal.ofReal |fderiv ℝ F x (EuclideanSpace.single i 1)|:=by
    intro x
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (euclidean_norm_le_coord_sum _).trans_eq ?_
    simp_rw [coordinate_gradient_eq]
  refine (lintegral_mono H).trans ?_
  rw [lintegral_finset_sum univ (fun i _=>(measurable_fderiv_apply_const ℝ F (EuclideanSpace.single i 1)).abs.ennreal_ofReal)]
  have H1:∀i:Fin d,(∫⁻x in Q,ENNReal.ofReal |fderiv ℝ F x (EuclideanSpace.single i 1)| ∂volume)≤
      ENNReal.ofReal (actualBumpCostConstant d*(a+D i)):=by
    intro i
    simpa [F,a,D,directionalLocalCharge,EuclideanSpace.norm_single] using
      grid_bump_directional_L1 hg hgc (EuclideanSpace.single i 1) hs M k S hbox hQ hpart hball
  refine (sum_le_sum fun i _=>H1 i).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (actualBumpCostConstant_nonneg d) (add_nonneg ha (hD i))),←mul_sum]
  congr 2
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

end
end R17
