import R17.ForcedGridRow

namespace R17
open Finset MeasureTheory Real Filter
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridMixedRow (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d):I→I→ℝ:=
  if k=0 then forcedRow ν (fun z=>paddedHat s z₀ z x)
    else gridReplacementRow s τ z₀ lab θ ν x

def gridMixedRate (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (k:ℕ) (x:X d) (n:I):ℝ:=
  if k=0 then 1 else gridReplacementRate s τ z₀ lab θ x n

def gridMixedCost (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d) (n:I):ℝ:=
  gridMixedRate s τ z₀ lab θ k x n+
    s*∑j,‖fderiv ℝ (fun y=>gridMixedRow s τ z₀ lab θ ν k y n j) x‖

lemma gridMixedRate_nonneg (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (k:ℕ) (x:X d) (n:I):
    0≤gridMixedRate s τ z₀ lab θ k x n:=by
  unfold gridMixedRate
  split_ifs
  · norm_num
  · exact gridReplacementRate_nonneg s τ z₀ lab θ x n

lemma gridMixedRate_le_one {s τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (k:ℕ) (x:X d) (n:I):
    gridMixedRate s τ z₀ lab θ k x n≤1:=by
  unfold gridMixedRate
  split_ifs
  · exact le_rfl
  · exact replacementRate_le_one hτ lab θ _ (fun z=>paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x) n

lemma gridMixedCost_nonneg {s τ:ℝ} (hs:0<s) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d) (n:I):
    0≤gridMixedCost s τ z₀ lab θ ν k x n:=by
  unfold gridMixedCost
  exact add_nonneg (gridMixedRate_nonneg s τ z₀ lab θ k x n)
    (mul_nonneg hs.le (sum_nonneg fun j _=>norm_nonneg _))

lemma gridMixedRow_stochastic {s τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d):
    RowStochastic (gridMixedRow s τ z₀ lab θ ν k x):=by
  unfold gridMixedRow
  split_ifs
  · exact forcedRow_stochastic ν _ (fun z=>paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x)
  · exact gridReplacementRow_stochastic hτ z₀ lab θ ν x

lemma gridMixedRow_lipschitz {s:ℝ} (hs:0<s) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (n j:I):
    ∃K:ℝ≥0,LipschitzWith K (fun x=>gridMixedRow s τ z₀ lab θ ν k x n j):=by
  unfold gridMixedRow
  by_cases h:k=0
  · simp only [if_pos h,forcedRow]
    apply finiteLipschitz_sum
    intro z
    obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ z
    let C:=pointMass (ν z) j
    refine ⟨K*‖C‖₊,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |paddedHat s z₀ z x*C-paddedHat s z₀ z y*C|≤(K*‖C‖₊:ℝ≥0)*dist x y
    rw [←sub_mul,abs_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs]
    have H:=hK.dist_le_mul x y
    rw [Real.dist_eq] at H
    nlinarith [mul_le_mul_of_nonneg_right H (abs_nonneg C)]
  · simp only [if_neg h]
    exact gridReplacementRow_lipschitz hs τ z₀ lab θ ν n j

def rowCap (d:ℕ):ℝ:=1+2*(2^d:ℝ)*(d:ℝ)
def rowCompareConstant (d:ℕ) (τ:ℝ):ℝ:=(1+4*(2^d:ℝ)*(d:ℝ))*(2+8/τ^2)

lemma rowCompareConstant_nonneg (d:ℕ) (τ:ℝ):0≤rowCompareConstant d τ:=by unfold rowCompareConstant;positivity

/-- The true forced-or-replacement row has uniform interior cost. -/
theorem gridMixedCost_cap {s τ:ℝ} (hs:0<s) (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) {x:X d}
    (hx:∀i,|x i|<s*(M:ℝ)) (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    gridMixedCost s τ z₀ lab θ ν k x n≤rowCap d:=by
  unfold gridMixedCost gridMixedRate gridMixedRow rowCap
  by_cases hk:k=0
  · simp only [if_pos hk]
    have H:=forcedGridRow_derivative_cap hs z₀ ν hx hd n
    linarith [show 0≤(2^d:ℝ)*(d:ℝ) by positivity]
  · simp only [if_neg hk]
    exact gridReplacementRow_cap hs hτ z₀ lab θ ν hx hd n

/-- Exact row comparison in the real physical coordinates of source
§4: rate+derivative at x and row distance to y are paid by the actual
endpoint rate at y plus the actual local angular defect. -/
theorem gridMixedRow_compare {s τ:ℝ} (hs:0<s) (hτ:0<τ)
    (z₀ q:LatticeIndex d M) (lab:I→X d)
    (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (ν:LatticeIndex d M→I) (k:ℕ) {x y:X d}
    (hx:∀i,|x i|<s*(M:ℝ)) (hy:∀i,|y i|<s*(M:ℝ))
    (hactive:∀z,tensorHat s z.1 x≠0∨tensorHat s z.1 y≠0→z∈gridNeighborhood 80 q)
    (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    let Θ:=preferredDirection a θ
    let c:=gridMixedRate s τ z₀ lab Θ k y n+spatialDefect a θ q
    gridMixedCost s τ z₀ lab Θ ν k x n≤rowCompareConstant d τ*c ∧
    rowL1 (gridMixedRow s τ z₀ lab Θ ν k x n) (gridMixedRow s τ z₀ lab Θ ν k y n)≤
      rowCompareConstant d τ*(‖x-y‖/s)*c:=by
  let Θ:=preferredDirection a θ
  let e:=spatialDefect a θ q
  let c:=gridMixedRate s τ z₀ lab Θ k y n+e
  let L:ℝ:=(2^d:ℝ)*(d:ℝ)
  have hL:0≤L:=by unfold L;positivity
  have he:0≤e:=spatialDefect_nonneg a θ q
  have hc:0≤c:=add_nonneg (gridMixedRate_nonneg s τ z₀ lab Θ k y n) he
  have hC:1+4*L≤rowCompareConstant d τ:=by
    change 1+4*L≤(1+4*(2^d:ℝ)*(d:ℝ))*(2+8/τ^2)
    have HA:(1:ℝ)≤2+8/τ^2:=by linarith [show 0≤8/τ^2 by positivity]
    have HL:0≤1+4*L:=by linarith
    exact (show 1+4*L=(1+4*L)*1 by ring).le.trans
      ((mul_le_mul_of_nonneg_left HA HL).trans_eq (by unfold L;ring))
  change _≤rowCompareConstant d τ*c ∧ _≤_
  by_cases hk:k=0
  · have hc1:1≤c:=by unfold c gridMixedRate;rw [if_pos hk];linarith
    have Hcost:=gridMixedCost_cap hs hτ z₀ lab Θ ν k hx hd n
    have Hd:=forcedGridRow_difference_cap hs z₀ ν hx hy n
    refine ⟨Hcost.trans ?_,?_⟩
    · have Hb:rowCap d≤rowCompareConstant d τ:=by unfold rowCap;unfold L at hC hL;linarith
      exact Hb.trans (by simpa using mul_le_mul_of_nonneg_left hc1 (rowCompareConstant_nonneg d τ))
    · unfold gridMixedRow
      simp only [if_pos hk]
      refine Hd.trans ?_
      have H0:2*L≤rowCompareConstant d τ:=by linarith
      have H1:=mul_le_mul_of_nonneg_right H0 (div_nonneg (norm_nonneg (x-y)) hs.le)
      have H2:=mul_le_mul_of_nonneg_left hc1 (mul_nonneg (rowCompareConstant_nonneg d τ) (div_nonneg (norm_nonneg (x-y)) hs.le))
      refine (show _=2*L*(‖x-y‖/s) by unfold L;ring).le.trans (H1.trans ?_)
      simpa only [mul_one] using H2
  · have H:=actualGridRow_estimate hs hτ z₀ q lab a θ ν hx hy hactive hd n
    let R:=gridReplacementRate s τ z₀ lab Θ y n
    let A:=2+8/τ^2
    let V:=2*R+8*e/τ^2
    have hR:0≤R:=gridReplacementRate_nonneg s τ z₀ lab Θ y n
    have hV:0≤V:=by unfold V;positivity
    have hA:0≤A:=by unfold A;positivity
    have hcR:c=R+e:=by unfold c gridMixedRate R;rw [if_neg hk]
    have HV:V≤A*c:=by
      rw [hcR]
      unfold A V
      have hτ2:0≤8/τ^2:=by positivity
      nlinarith [mul_nonneg hτ2 hR,show 8*e/τ^2=(8/τ^2)*e by ring]
    have hcost:gridMixedCost s τ z₀ lab Θ ν k x n≤(1+2*L)*V:=by
      unfold gridMixedCost gridMixedRate gridMixedRow
      simp only [if_neg hk]
      have H1:=H.1
      have H2:=H.2.2
      change gridReplacementRate s τ z₀ lab Θ x n≤V at H1
      have H2':s*(∑j,‖fderiv ℝ (fun z=>gridReplacementRow s τ z₀ lab Θ ν z n j) x‖)≤2*L*V:=H2.trans_eq (by unfold L V R e Θ;ring)
      nlinarith
    refine ⟨hcost.trans ?_,?_⟩
    · have HC:1+2*L≤1+4*L:=by linarith
      refine (mul_le_mul_of_nonneg_right HC hV).trans ?_
      have HH:=mul_le_mul_of_nonneg_left HV (show 0≤1+4*L by positivity)
      convert HH using 1 <;> (simp only [L,A,rowCompareConstant];ring)
    · unfold gridMixedRow
      simp only [if_neg hk]
      have Hd:=H.2.1
      change _≤ 4*(2^d:ℝ)*(d:ℝ)/s*‖x-y‖*V at Hd
      refine Hd.trans ?_
      have H1:=mul_le_mul_of_nonneg_right (show 4*L≤1+4*L by linarith)
        (mul_nonneg (div_nonneg (norm_nonneg (x-y)) hs.le) hV)
      have H2:=mul_le_mul_of_nonneg_left HV (mul_nonneg (show 0≤1+4*L by positivity) (div_nonneg (norm_nonneg (x-y)) hs.le))
      refine (show _=4*L*(‖x-y‖/s*V) by unfold L;ring).le.trans (H1.trans ?_)
      convert H2 using 1 <;> (simp only [L,A,rowCompareConstant];ring)

end
end R17
