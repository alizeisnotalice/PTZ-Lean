import R17.DirectionSpatialRows
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace R17
open Real Metric Set Finset Filter
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

/-- Zero-value nonnegative hats have zero actual Frechet derivative
at every point, even under the usual fderiv convention outside the
differentiability set. This removes inactive hats from the row cost. -/
lemma nonnegative_zero_fderiv {f:X d→ℝ} (hf:∀x,0≤f x) {x:X d} (hx:f x=0):
    fderiv ℝ f x=0 := by
  apply IsLocalMin.fderiv_eq_zero
  exact Eventually.of_forall (fun y=>by rw [hx];exact hf y)

/-- Real differentiable replacement row with the actual local partition
of unity. The derivative of the unit-mass component cancels, and only
the probability-weighted active hat variations are charged. -/
theorem replacementRow_gradient {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ:Z→X d→ℝ) {x:X d}
    (hpartition:∀ᶠ y in 𝓝 x,(∑z,φ z y)=1)
    (hd:∀z,DifferentiableAt ℝ (φ z) x) (n:I):
    (∑j,‖fderiv ℝ (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j) x‖)≤
      2*∑z,replaceProbability τ (lab n) (θ z)*‖fderiv ℝ (φ z) x‖ := by
  let p:=fun z=>replaceProbability τ (lab n) (θ z)
  let D:=fun z=>fderiv ℝ (φ z) x
  have hder (j:I):
      fderiv ℝ (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j) x=
        ∑z,(p z*(pointMass (ν z) j-pointMass n j)) • D z := by
    have he : (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j)=ᶠ[𝓝 x]
        fun y=>pointMass n j+∑z,(p z*(pointMass (ν z) j-pointMass n j))*φ z y := by
      filter_upwards [hpartition] with y hy
      rw [replacementRow_linear τ lab θ ν _ hy]
      congr 1
      apply sum_congr rfl
      intro z _
      unfold p
      ring
    have H : HasFDerivAt (fun y=>pointMass n j+∑z,(p z*(pointMass (ν z) j-pointMass n j))*φ z y)
       (∑z,(p z*(pointMass (ν z) j-pointMass n j)) • D z) x :=
      (HasFDerivAt.sum (fun z _=>(hd z).hasFDerivAt.const_mul _)).const_add _
    exact (H.congr_of_eventuallyEq he).fderiv
  simp_rw [hder]
  refine (sum_le_sum fun j _=>norm_sum_le _ _).trans ?_
  have hp:∀z,0≤p z:=fun z=>replaceProbability_nonneg _ _ _
  simp_rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp _)]
  rw [sum_comm]
  have H:∀z:Z,(∑j,p z*|pointMass (ν z) j-pointMass n j| *‖D z‖)=
      p z*‖D z‖*rowL1 (pointMass (ν z)) (pointMass n):=by
    intro z
    unfold rowL1
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  change (∑z,∑j,p z*|pointMass (ν z) j-pointMass n j| *‖D z‖)≤_
  simp_rw [H]
  refine (sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (pointMass_distance_le_two (ν z) n)
    (mul_nonneg (replaceProbability_nonneg _ _ _) (norm_nonneg _))).trans_eq ?_
  rw [←sum_mul,mul_comm]

/-- Inactive derivative removal and active probability dominance give
the actual local l¹ derivative cost, with cardinality of active hats
rather than the total (arbitrarily large) spatial grid. -/
theorem replacementRow_gradient_active {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ:Z→X d→ℝ) {x:X d}
    (hpartition:∀ᶠ y in 𝓝 x,(∑z,φ z y)=1)
    (hd:∀z,DifferentiableAt ℝ (φ z) x)
    (hn:∀z y,0≤φ z y) (n:I) {M K:ℝ} (hM:0≤M) (hK:0≤K)
    (hprob:∀z,φ z x≠0→ replaceProbability τ (lab n) (θ z)≤M)
    (hder:∀z,‖fderiv ℝ (φ z) x‖≤K):
    (∑j,‖fderiv ℝ (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j) x‖)≤
      2*((univ.filter (fun z=>φ z x≠0)).card:ℝ)*M*K := by
  refine (replacementRow_gradient lab θ ν φ hpartition hd n).trans ?_
  rw [show 2*((univ.filter (fun z=>φ z x≠0)).card:ℝ)*M*K=2*(((univ.filter (fun z=>φ z x≠0)).card:ℝ)*M*K) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num:0≤(2:ℝ))
  rw [←sum_filter_add_sum_filter_not (s:=univ) (p:=fun z=>φ z x≠0)
    (f:=fun z=>replaceProbability τ (lab n) (θ z)*‖fderiv ℝ (φ z) x‖)]
  have hzero:(∑z∈univ.filter (fun z=>¬φ z x≠0),replaceProbability τ (lab n) (θ z)*‖fderiv ℝ (φ z) x‖)=0:=by
    apply sum_eq_zero
    intro z hz
    have hφ:φ z x=0:=by simpa using (mem_filter.mp hz).2
    rw [nonnegative_zero_fderiv (hn z) hφ,norm_zero,mul_zero]
  rw [hzero,add_zero]
  refine (sum_le_sum (fun z hz=>mul_le_mul (hprob z (mem_filter.mp hz).2) (hder z)
    (norm_nonneg _) hM)).trans_eq ?_
  simp [mul_assoc]

end
end R17
