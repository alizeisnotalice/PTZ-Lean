import R17.ActualGridReverse
import R17.PacketCost

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ} [Nonempty (Fin d)]

def directionalFineErrorNorm {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0<s₀) (M l:ℕ) (q:LatticeIndex d M):ℝ:=
  ∫y,|(cancellationError volume (actualGridWeight s₀ M)
    (gridFineDensities (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
      Measurable (fun y=>fderiv ℝ g y w)) (scalar_directional_integrable hg hgc w) hs M) l q).val y| ∂volume

lemma directionalFineErrorNorm_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0<s₀) (M l:ℕ) (q:LatticeIndex d M):
    0≤directionalFineErrorNorm hg hgc w hs M l q :=
  integral_nonneg fun _=>abs_nonneg _

/-- Actual directional cancellation budget for arbitrary (not
unit-normalized) cone vectors. -/
theorem directionalFineErrorNorm_total {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0<s₀) (M:ℕ) (hM:0<M) (N:ℕ):
    (∑l∈range (N+1),∑q:LatticeIndex d M,directionalFineErrorNorm hg hgc w hs M l q)≤
      ‖w‖*(∫y,‖gradient g y‖ ∂volume) := by
  let hm:Measurable (fun y=>fderiv ℝ g y w):=((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  let hI:=scalar_directional_integrable hg hgc w
  have H:=actualGrid_total_cancellation hm hI hs M hM N
  have Hr:=totalDensityNorm_nonneg (volume:Measure (X d))
    (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hm hI hs M) N)
  have H0 : (∑l∈range (N+1),∑q:LatticeIndex d M,directionalFineErrorNorm hg hgc w hs M l q)≤
      ∫y,|fderiv ℝ g y w| ∂volume:=by
    unfold totalDensityNorm at H Hr
    unfold directionalFineErrorNorm
    exact (le_add_of_nonneg_right Hr).trans H
  refine H0.trans ?_
  rw [←integral_const_mul]
  apply integral_mono hI.abs ((actualGradient_integrable hg hgc).norm.const_mul _)
  intro y
  change |fderiv ℝ g y w|≤‖w‖*‖gradient g y‖
  rw [←Real.norm_eq_abs,gradient_norm_eq,mul_comm]
  exact (fderiv ℝ g y).le_opNorm w

lemma directionalResidual_norm_bound {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (q:LatticeIndex d M)
    (hbox:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)):
    (∫y,|(cancellationResidual volume (actualGridWeight s₀ M)
      (gridFineDensities (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
        Measurable (fun y=>fderiv ℝ g y w)) (scalar_directional_integrable hg hgc w) hs M) k q).val y| ∂volume)
      ≤‖w‖*gridMass (physicalScale s₀ k) q.1 (gradient g) := by
  let hm:Measurable (fun y=>fderiv ℝ g y w):=((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  let hI:=scalar_directional_integrable hg hgc w
  change (∫y,|(actualResidual volume (cancellationInput volume (actualGridWeight s₀ M)
    (gridFineDensities hm hI hs M) k q)).val y| ∂volume)≤_
  rw [cancellationResidual_norm_eq_abs]
  have H:=cancellationResidual_mass volume (actualGridWeight s₀ M) (gridFineDensities hm hI hs M) k q
  have H':(∫y,(cancellationInput volume (actualGridWeight s₀ M) (gridFineDensities hm hI hs M) k q).val y ∂volume)=
    ∫y,(rawMultiscaleDensity volume (actualGridWeight s₀ M) (gridFineDensities hm hI hs M) k q).val y ∂volume :=
    (actualDensitySplit volume _).rem_mass.symm.trans H
  rw [H']
  simp_rw [gridScalar_raw_identity hm hI hs M (scalar_directional_box hbox w) k q]
  rw [gridScalar_directional_mass hg hgc (physicalScale_pos hs k),InnerProductSpace.toDual_apply]
  exact abs_real_inner_le_norm _ _

lemma coneVec_norm_le_two (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d) (j:ConeIndex d):
    ‖coneVec e i0 j‖≤2 := by
  cases j with
  | none => simp [coneVec,e.orthonormal.norm_eq_one]
  | some ij =>
    rcases ij with ⟨i,b⟩
    cases b
    · simp only [coneVec,Bool.false_eq_true,if_false]
      exact (norm_sub_le _ _).trans_eq (by simp [e.orthonormal.norm_eq_one];norm_num)
    · simp only [coneVec,if_true]
      exact (norm_add_le _ _).trans_eq (by simp [e.orthonormal.norm_eq_one];norm_num)

/-- Actual source charge inequality: the bad cells contribute only
their vector masses (times the finite number of cone directions),
and the remaining terms are precisely the fine-error charges. -/
theorem directionalErrorCost_bound {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
    (hbox:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)):
    directionalErrorCost hg hgc hs M k S e i0≤
      2*(Fintype.card (ConeIndex d):ℝ)*
        (∑q∈S.filter (fun q=>goodGridLabel e i0 (physicalScale s₀ k) g q=false),
          gridMass (physicalScale s₀ k) q.1 (gradient g))+
      ∑j:ConeIndex d,∑q∈S,∑l∈range (k+1),(3/4:ℝ)^(k-l)*∑z:LatticeIndex d M,
        composedCoeff (actualGridWeight s₀ M) k l q z*
          directionalFineErrorNorm hg hgc (coneVec e i0 j) hs M l z := by
  let good:LatticeIndex d M→Bool:=goodGridLabel e i0 (physicalScale s₀ k) g
  let B:=∑q∈S.filter (fun q=>good q=false),gridMass (physicalScale s₀ k) q.1 (gradient g)
  let C:=fun j:ConeIndex d=>∑q∈S,∑l∈range (k+1),(3/4:ℝ)^(k-l)*∑z:LatticeIndex d M,
    composedCoeff (actualGridWeight s₀ M) k l q z*directionalFineErrorNorm hg hgc (coneVec e i0 j) hs M l z
  unfold directionalErrorCost
  refine (sum_le_sum (fun j _=>localPacketCost_sum
    (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable)
    (scalar_directional_integrable hg hgc (coneVec e i0 j)) hs M k S good)).trans ?_
  refine (sum_le_sum (fun j _=>add_le_add_right (show _≤2*B from ?_) (C j))).trans_eq ?_
  · unfold B
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    exact (directionalResidual_norm_bound hg hgc (coneVec e i0 j) hs M k q hbox).trans
      (mul_le_mul_of_nonneg_right (coneVec_norm_le_two e i0 j) (gridMass_nonneg _ _ _))
  · rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    change _=2*(Fintype.card (ConeIndex d):ℝ)*B+∑j,C j
    rw [Finset.card_univ]
    ring

end
end R17
