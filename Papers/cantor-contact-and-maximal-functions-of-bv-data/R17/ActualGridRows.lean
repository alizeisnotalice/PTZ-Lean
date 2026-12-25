import R17.PaddedHats
import R17.DirectionBadLabels

namespace R17
open Finset Real Metric Set Filter MeasureTheory
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2100000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridReplacementRow (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (x:X d):I→I→ℝ:=
  replacementRow τ lab θ ν (fun z=> paddedHat s z₀ z x)

def gridReplacementRate (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (x:X d) (n:I):ℝ:=
  replacementRate τ lab θ (fun z=> paddedHat s z₀ z x) n

lemma gridReplacementRow_stochastic {s τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (x:X d):
    RowStochastic (gridReplacementRow s τ z₀ lab θ ν x):=
  replacementRow_stochastic hτ lab θ ν _ (fun z=> paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x)

lemma gridReplacementRate_nonneg (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (x:X d) (n:I):
    0≤ gridReplacementRate s τ z₀ lab θ x n:=
  replacementRate_nonneg lab θ _ (fun z=> paddedHat_nonneg s z₀ z x) n

lemma gridReplacementRow_lipschitz {s:ℝ} (hs:0< s) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (n j:I):
    ∃K:ℝ≥0,LipschitzWith K (fun x=> gridReplacementRow s τ z₀ lab θ ν x n j):=by
  unfold gridReplacementRow replacementRow
  apply finiteLipschitz_sum
  intro z
  obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ z
  let C:ℝ:=(1-replaceProbability τ (lab n) (θ z))*pointMass n j+
      replaceProbability τ (lab n) (θ z)*pointMass (ν z) j
  refine ⟨K*‖C‖₊,?_⟩
  change LipschitzWith _ (fun x=> paddedHat s z₀ z x*C)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,←sub_mul,abs_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs]
  have H:=hK.dist_le_mul x y
  rw [Real.dist_eq] at H
  nlinarith only [mul_le_mul_of_nonneg_right H (abs_nonneg C)]

/-- True local row estimates at two physical points of the padded
interior. The angular defect is computed from the actual preferred
grid direction and both actual active hat sets. -/
theorem actualGridRow_estimate {s τ:ℝ} (hs:0< s) (hτ:0<τ)
    (z₀ q:LatticeIndex d M) (lab:I→X d)
    (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (ν:LatticeIndex d M→I) {x y:X d}
    (hx:∀i,|x i|< s*(M:ℝ)) (hy:∀i,|y i|< s*(M:ℝ))
    (hactive:∀z,tensorHat s z.1 x≠0∨tensorHat s z.1 y≠0→z∈gridNeighborhood 80 q)
    (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    let Θ:=preferredDirection a θ
    let L:=2*gridReplacementRate s τ z₀ lab Θ y n+8*spatialDefect a θ q/τ^2
    gridReplacementRate s τ z₀ lab Θ x n≤ L ∧
    rowL1 (gridReplacementRow s τ z₀ lab Θ ν x n)
      (gridReplacementRow s τ z₀ lab Θ ν y n)≤4*(2^d:ℝ)*(d:ℝ)/s*‖x-y‖*L ∧
    s*(∑j,‖fderiv ℝ (fun z=> gridReplacementRow s τ z₀ lab Θ ν z n j) x‖)≤
      2*(2^d:ℝ)*(d:ℝ)*L := by
  classical
  let Θ:=preferredDirection a θ
  let P:=fun z:LatticeIndex d M=> paddedHat s z₀ z
  let e:=spatialDefect a θ q
  let L:=2*gridReplacementRate s τ z₀ lab Θ y n+8*e/τ^2
  have hL:0≤ L:=by
    unfold L
    exact add_nonneg (mul_nonneg (by norm_num) (gridReplacementRate_nonneg s τ z₀ lab Θ y n))
      (div_nonneg (mul_nonneg (by norm_num) (spatialDefect_nonneg a θ q)) (sq_nonneg _))
  have hprob:∀z,P z x≠0∨P z y≠0→ replaceProbability τ (lab n) (Θ z)≤ L:=by
    intro z hz
    apply active_replace_compare hτ lab Θ (fun z=> P z y) (fun z=> paddedHat_nonneg s z₀ z y)
      (paddedHat_sum s z₀ y) n z (θ q) (spatialDefect_nonneg a θ q)
    · apply spatialDefect_dominates
      apply hactive
      simpa only [P,paddedHat_eq_interior hs z₀ _ hx,paddedHat_eq_interior hs z₀ _ hy] using hz
    · intro z' hz'
      apply spatialDefect_dominates
      apply hactive
      right
      simpa only [P,paddedHat_eq_interior hs z₀ _ hy] using hz'
  have hP:∀z,0≤ P z x:=fun z=> paddedHat_nonneg s z₀ z x
  change gridReplacementRate s τ z₀ lab Θ x n≤ L ∧ _∧_
  refine ⟨?_,?_,?_⟩
  · change (∑z,P z x*replaceProbability τ (lab n) (Θ z))≤ L
    calc
      _≤∑z,P z x*L:=sum_le_sum fun z _=> by
        by_cases hz:P z x=0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (hprob z (Or.inl hz)) (hP z)
      _=L:=by rw [←sum_mul,paddedHat_sum,one_mul]
  · have hcard:((univ:Finset (LatticeIndex d M)).filter (fun z=> P z x≠0∨P z y≠0)).card≤2*2^d:=by
      rw [Finset.filter_or]
      refine (Finset.card_union_le _ _).trans ?_
      have Hx:=paddedHat_active_card_interior hs z₀ hx
      have Hy:=paddedHat_active_card_interior hs z₀ hy
      change _ ≤ 2*2^d
      exact (add_le_add Hx Hy).trans_eq (by ring)
    have hhat:∀z,|P z x-P z y|≤((d:ℝ)/s)*‖x-y‖:=by
      intro z
      dsimp only [P]
      rw [paddedHat_eq_interior hs z₀ _ hx,paddedHat_eq_interior hs z₀ _ hy]
      have H:=(tensorHat_lipschitz hs z.1).dist_le_mul x y
      simpa [Real.dist_eq,dist_eq_norm,div_eq_mul_inv] using H
    have H:=replacementRow_active_L1 lab Θ ν (fun z=> P z x) (fun z=> P z y)
      (paddedHat_sum s z₀ x) (paddedHat_sum s z₀ y) n hL
      (mul_nonneg (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le) (norm_nonneg _)) hprob hhat
    refine H.trans ?_
    have Hc:(((univ:Finset (LatticeIndex d M)).filter (fun z=> P z x≠0∨P z y≠0)).card:ℝ)≤2*(2^d:ℝ):=by exact_mod_cast hcard
    have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hc (by norm_num:0≤(2:ℝ)))
      (mul_nonneg (mul_nonneg (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le) (norm_nonneg (x-y))) hL)
    convert HH using 1 <;> ring
  · have H:=replacementRow_gradient_active lab Θ ν P (x:=x)
      (Eventually.of_forall (fun x=> paddedHat_sum s z₀ x)) hd
      (fun z x=> paddedHat_nonneg s z₀ z x) n hL
      (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le) (fun z hz=> hprob z (Or.inl hz))
      (fun z=> paddedHat_derivative_interior hs z₀ z hx)
    have hc:(((univ:Finset (LatticeIndex d M)).filter (fun z=> P z x≠0)).card:ℝ)≤(2^d:ℝ):=by
      exact_mod_cast paddedHat_active_card_interior hs z₀ hx
    refine (mul_le_mul_of_nonneg_left H hs.le).trans ?_
    have HH:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num:0≤(2:ℝ))) hL)
      (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le)) hs.le
    change _ ≤ 2*(2^d:ℝ)*(d:ℝ)*L
    convert HH using 1
    field_simp [hs.ne']
    ring

end
end R17
