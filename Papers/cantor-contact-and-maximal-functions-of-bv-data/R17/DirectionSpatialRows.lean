import R17.DirectionTransition
import R17.HatLipschitz
import R17.MarkovGradient

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

lemma replacementRow_linear (τ:ℝ) (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ:Z→ℝ) (hs:∑z,φ z=1) (n j:I):
    replacementRow τ lab θ ν φ n j=pointMass n j+
      ∑z,φ z*replaceProbability τ (lab n) (θ z)*(pointMass (ν z) j-pointMass n j) := by
  unfold replacementRow
  have he:∀z,φ z*((1-replaceProbability τ (lab n) (θ z))*pointMass n j+
      replaceProbability τ (lab n) (θ z)*pointMass (ν z) j)=φ z*pointMass n j+
        φ z*replaceProbability τ (lab n) (θ z)*(pointMass (ν z) j-pointMass n j):=by
    intro z
    ring
  simp_rw [he]
  rw [sum_add_distrib,←sum_mul,hs,one_mul]

lemma pointMass_distance_le_two (i j:I):rowL1 (pointMass i) (pointMass j)≤2:=by
  unfold rowL1
  calc
    _≤∑k,(pointMass i k+pointMass j k):=sum_le_sum fun k _=>by
      simpa only [abs_of_nonneg (pointMass_nonneg _ _)] using abs_sub (pointMass i k) (pointMass j k)
    _=2:=by rw [sum_add_distrib,pointMass_sum,pointMass_sum];norm_num

/-- Exact weighted active-hat row comparison. Neither a positive lower
bound on hat weights nor number of all grid points occurs. -/
theorem replacementRow_difference (τ:ℝ) (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ ψ:Z→ℝ) (hφ:∑z,φ z=1) (hψ:∑z,ψ z=1) (n:I):
    rowL1 (replacementRow τ lab θ ν φ n) (replacementRow τ lab θ ν ψ n)≤
      2*∑z,|φ z-ψ z| *replaceProbability τ (lab n) (θ z):=by
  unfold rowL1
  simp_rw [replacementRow_linear τ lab θ ν φ hφ,replacementRow_linear τ lab θ ν ψ hψ,add_sub_add_left_eq_sub,
    ←sum_sub_distrib,←sub_mul]
  have H:∀j:I,|(∑z,(φ z-ψ z)*replaceProbability τ (lab n) (θ z)*(pointMass (ν z) j-pointMass n j))|≤
      ∑z,|φ z-ψ z| *replaceProbability τ (lab n) (θ z)*|pointMass (ν z) j-pointMass n j| := by
    intro j
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    apply sum_congr rfl
    intro z _
    rw [abs_mul,abs_mul,abs_of_nonneg (replaceProbability_nonneg _ _ _)]
  refine (sum_le_sum fun j _=>H j).trans ?_
  rw [sum_comm]
  simp_rw [←mul_sum]
  refine (sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (pointMass_distance_le_two (ν z) n)
    (mul_nonneg (abs_nonneg _) (replaceProbability_nonneg _ _ _))).trans_eq ?_
  rw [←sum_mul,mul_comm]

/-- Source's active replacement probability dominance by the
endpoint-averaged row rate plus spatial angular defect. -/
theorem active_replace_compare {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d)
    (ψ:Z→ℝ) (hψ:∀z,0≤ψ z) (hs:∑z,ψ z=1)
    (n:I) (z:Z) (θq:X d) {e:ℝ} (he:0≤e)
    (hz:‖θ z-θq‖^2≤e)
    (hactive:∀w,ψ w≠0→‖θ w-θq‖^2≤e):
    replaceProbability τ (lab n) (θ z)≤
      2*replacementRate τ lab θ ψ n+8*e/τ^2 := by
  have hpair:∀w,ψ w≠0→ replaceProbability τ (lab n) (θ z)≤
      2*replaceProbability τ (lab n) (θ w)+8*e/τ^2 := by
    intro w hw
    have H:=norm_sub_le (θ z-θq) (θ w-θq)
    rw [sub_sub_sub_cancel_right] at H
    have hsq:‖θ z-θ w‖^2≤4*e:=by
      have h1:‖θ z-θ w‖^2≤(‖θ z-θq‖+‖θ w-θq‖)^2:=by
        exact pow_le_pow_left₀ (norm_nonneg _) H 2
      nlinarith [sq_nonneg (‖θ z-θq‖-‖θ w-θq‖),hactive w hw,h1]
    refine (replaceProbability_compare hτ (lab n) (θ z) (θ w)).trans ?_
    rw [div_pow]
    have HH:‖θ z-θ w‖^2/τ^2≤4*e/τ^2:=div_le_div_of_nonneg_right hsq (sq_nonneg _)
    rw [show 8*e/τ^2=2*(4*e/τ^2) by ring]
    linarith
  have hmul:∀w,ψ w*replaceProbability τ (lab n) (θ z)≤
      ψ w*(2*replaceProbability τ (lab n) (θ w)+8*e/τ^2):=by
    intro w
    by_cases hw:ψ w=0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_left (hpair w hw) (hψ w)
  have H := sum_le_sum (s:=univ) (fun w _=>hmul w)
  rw [←sum_mul,hs,one_mul] at H
  unfold replacementRate
  simp_rw [mul_add,show ∀w,ψ w*(2*replaceProbability τ (lab n) (θ w))=
    2*(ψ w*replaceProbability τ (lab n) (θ w)) by intro w;ring] at H
  rw [sum_add_distrib,←mul_sum,←sum_mul,hs,one_mul] at H
  exact H

/-- The actual finite grid-independent comparison follows by restricting
to the active support union. A bound M for every active replacement
probability is the genuine endpoint row rate plus angular cost above. -/
theorem replacementRow_active_L1 {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ ψ:Z→ℝ) (hφ:∑z,φ z=1) (hψ:∑z,ψ z=1) (n:I)
    {M δ:ℝ} (hM:0≤M) (hδ:0≤δ)
    (hprob:∀z,φ z≠0∨ψ z≠0→ replaceProbability τ (lab n) (θ z)≤M)
    (hhat:∀z,|φ z-ψ z|≤δ):
    rowL1 (replacementRow τ lab θ ν φ n) (replacementRow τ lab θ ν ψ n)≤
      2*((univ.filter (fun z=>φ z≠0∨ψ z≠0)).card:ℝ)*δ*M := by
  refine (replacementRow_difference τ lab θ ν φ ψ hφ hψ n).trans ?_
  rw [show 2*((univ.filter (fun z=>φ z≠0∨ψ z≠0)).card:ℝ)*δ*M=
      2*(((univ.filter (fun z=>φ z≠0∨ψ z≠0)).card:ℝ)*δ*M) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num:0≤(2:ℝ))
  rw [←sum_filter_add_sum_filter_not (s:=univ) (p:=fun z=>φ z≠0∨ψ z≠0)
    (f:=fun z=>|φ z-ψ z| *replaceProbability τ (lab n) (θ z))]
  have hzero : (∑z∈univ.filter (fun z=>¬(φ z≠0∨ψ z≠0)),|φ z-ψ z| *
      replaceProbability τ (lab n) (θ z))=0:=by
    apply sum_eq_zero
    intro z hz
    have H:φ z=0∧ψ z=0:=by simpa using (mem_filter.mp hz).2
    simp [H.1,H.2]
  rw [hzero,add_zero]
  refine (sum_le_sum (fun z hz=>mul_le_mul (hhat z) (hprob z (mem_filter.mp hz).2)
    (replaceProbability_nonneg _ _ _) hδ)).trans_eq ?_
  simp [mul_assoc]

end
end R17
