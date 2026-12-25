import R17.ActualGridRows
import R17.MarginalHistoryTransfer

namespace R17
open Finset MeasureTheory Real Filter
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2100000
variable {d M:ℕ} [Nonempty (Fin d)]
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

/-- Difference of two actual forced first rows, with the same label
lookup. The signed difference costs at most the actual hat l1 gap. -/
lemma forcedRow_difference (ν:Z→I) (φ ψ:Z→ℝ) (n:I):
    rowL1 (forcedRow ν φ n) (forcedRow ν ψ n)≤∑z,|φ z-ψ z|:=by
  unfold rowL1 forcedRow
  simp_rw [←sum_sub_distrib,←sub_mul]
  refine (sum_le_sum (fun j _=>abs_sum_le_sum_abs _ _)).trans_eq ?_
  simp_rw [abs_mul,abs_of_nonneg (pointMass_nonneg _ _)]
  rw [sum_comm]
  simp_rw [←mul_sum,pointMass_sum,mul_one]

lemma forcedRow_derivative (ν:Z→I) (φ:Z→X d→ℝ) {x:X d}
    (hd:∀z,DifferentiableAt ℝ (φ z) x) (n:I):
    (∑j,‖fderiv ℝ (fun y=>forcedRow ν (fun z=>φ z y) n j) x‖)≤∑z,‖fderiv ℝ (φ z) x‖:=by
  have H:∀j,fderiv ℝ (fun y=>forcedRow ν (fun z=>φ z y) n j) x=
      ∑z,pointMass (ν z) j • fderiv ℝ (φ z) x:=by
    intro j
    exact (HasFDerivAt.sum (fun z _=>(hd z).hasFDerivAt.mul_const (pointMass (ν z) j))).fderiv
  simp_rw [H]
  refine (sum_le_sum fun j _=>norm_sum_le _ _).trans_eq ?_
  simp_rw [norm_smul,Real.norm_of_nonneg (pointMass_nonneg _ _)]
  rw [sum_comm]
  simp_rw [←sum_mul,pointMass_sum,one_mul]

/-- Uniform derivative cap for all actual first rows, independent
of the size of the finite lattice index set. -/
theorem forcedGridRow_derivative_cap {s:ℝ} (hs:0<s)
    (z₀:LatticeIndex d M) (ν:LatticeIndex d M→I) {x:X d}
    (hx:∀i,|x i|<s*(M:ℝ)) (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    s*(∑j,‖fderiv ℝ (fun y=>forcedRow ν (fun z=>paddedHat s z₀ z y) n j) x‖)≤(2^d:ℝ)*(d:ℝ):=by
  refine (mul_le_mul_of_nonneg_left (forcedRow_derivative ν (paddedHat s z₀) hd n) hs.le).trans ?_
  have hzero:∀z:LatticeIndex d M,paddedHat s z₀ z x=0→‖fderiv ℝ (paddedHat s z₀ z) x‖=0:=by
    intro z hz
    rw [nonnegative_zero_fderiv (paddedHat_nonneg s z₀ z) hz,norm_zero]
  let S:Finset (LatticeIndex d M):=univ.filter (fun z=>paddedHat s z₀ z x≠0)
  have H:(∑z:LatticeIndex d M,‖fderiv ℝ (paddedHat s z₀ z) x‖)=
      ∑z∈S,‖fderiv ℝ (paddedHat s z₀ z) x‖:=by
    rw [←sum_subset (subset_univ S)]
    intro z hzu hz
    exact hzero z (by simpa [S] using hz)
  rw [H]
  have Hs:(∑z∈S,‖fderiv ℝ (paddedHat s z₀ z) x‖)≤∑z∈S,(d:ℝ)/s:=
    sum_le_sum (fun z _=>paddedHat_derivative_interior hs z₀ z hx)
  rw [sum_const,nsmul_eq_mul] at Hs
  have hc:(S.card:ℝ)≤(2^d:ℝ):=by exact_mod_cast paddedHat_active_card_interior hs z₀ hx
  refine (mul_le_mul_of_nonneg_left Hs hs.le).trans ?_
  have Hc:=mul_le_mul_of_nonneg_right hc (div_nonneg (Nat.cast_nonneg d) hs.le)
  refine (mul_le_mul_of_nonneg_left Hc hs.le).trans_eq ?_
  field_simp [hs.ne']

/-- Physical first-row difference, retaining the uniform active-hat
count and actual Euclidean displacement. -/
theorem forcedGridRow_difference_cap {s:ℝ} (hs:0<s)
    (z₀:LatticeIndex d M) (ν:LatticeIndex d M→I) {x y:X d}
    (hx:∀i,|x i|<s*(M:ℝ)) (hy:∀i,|y i|<s*(M:ℝ)) (n:I):
    rowL1 (forcedRow ν (fun z=>paddedHat s z₀ z x) n)
      (forcedRow ν (fun z=>paddedHat s z₀ z y) n)≤2*(2^d:ℝ)*(d:ℝ)/s*‖x-y‖:=by
  refine (forcedRow_difference ν _ _ n).trans ?_
  let S:Finset (LatticeIndex d M):=univ.filter (fun z=>paddedHat s z₀ z x≠0∨paddedHat s z₀ z y≠0)
  have he:(∑z:LatticeIndex d M,|paddedHat s z₀ z x-paddedHat s z₀ z y|)=
      ∑z∈S,|paddedHat s z₀ z x-paddedHat s z₀ z y|:=by
    rw [←sum_subset (subset_univ S)]
    intro z hzu hz
    have H: paddedHat s z₀ z x=0∧paddedHat s z₀ z y=0:=by simpa [S] using hz
    simp [H.1,H.2]
  rw [he]
  have hh:∀z:LatticeIndex d M,|paddedHat s z₀ z x-paddedHat s z₀ z y|≤((d:ℝ)/s)*‖x-y‖:=by
    intro z
    rw [paddedHat_eq_interior hs z₀ _ hx,paddedHat_eq_interior hs z₀ _ hy]
    simpa [Real.dist_eq,dist_eq_norm,div_eq_mul_inv] using (tensorHat_lipschitz hs z.1).dist_le_mul x y
  refine (sum_le_sum fun z _=>hh z).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc:S.card≤2*2^d:=by
    unfold S
    rw [filter_or]
    exact (Finset.card_union_le _ _).trans ((add_le_add (paddedHat_active_card_interior hs z₀ hx)
      (paddedHat_active_card_interior hs z₀ hy)).trans_eq (by ring))
  have Hc:(S.card:ℝ)≤2*(2^d:ℝ):=by exact_mod_cast hc
  have H:=mul_le_mul_of_nonneg_right Hc (mul_nonneg (div_nonneg (Nat.cast_nonneg d) hs.le) (norm_nonneg (x-y)))
  convert H using 1 <;> ring

/-- True global upper row cost on the padded interior for replacement
steps (rate at most one and actual derivatives at most 2^d d/s). -/
theorem gridReplacementRow_cap {s τ:ℝ} (hs:0<s) (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (θ:LatticeIndex d M→X d)
    (ν:LatticeIndex d M→I) {x:X d} (hx:∀i,|x i|<s*(M:ℝ))
    (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    gridReplacementRate s τ z₀ lab θ x n+
      s*(∑j,‖fderiv ℝ (fun y=>gridReplacementRow s τ z₀ lab θ ν y n j) x‖)≤
      1+2*(2^d:ℝ)*(d:ℝ):=by
  have hR:=replacementRate_le_one hτ lab θ (fun z=>paddedHat s z₀ z x)
    (fun z=>paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x) n
  have H:=replacementRow_gradient_active lab θ ν (paddedHat s z₀) (x:=x)
    (Eventually.of_forall (paddedHat_sum s z₀)) hd (paddedHat_nonneg s z₀) n
    (by norm_num:0≤(1:ℝ)) (div_nonneg (Nat.cast_nonneg d) hs.le)
    (fun z _=>replaceProbability_le_one hτ _ _)
    (fun z=>paddedHat_derivative_interior hs z₀ z hx)
  rw [mul_one] at H
  have hc:(((univ:Finset (LatticeIndex d M)).filter (fun z=>paddedHat s z₀ z x≠0)).card:ℝ)≤2^d:=by
    exact_mod_cast paddedHat_active_card_interior hs z₀ hx
  have Hb: s*(∑j,‖fderiv ℝ (fun y=>gridReplacementRow s τ z₀ lab θ ν y n j) x‖)≤2*(2^d:ℝ)*(d:ℝ):=by
    refine (mul_le_mul_of_nonneg_left H hs.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by norm_num:0≤(2:ℝ))) (div_nonneg (Nat.cast_nonneg d) hs.le)) hs.le).trans_eq ?_
    field_simp [hs.ne']
  exact add_le_add hR Hb

end
end R17
