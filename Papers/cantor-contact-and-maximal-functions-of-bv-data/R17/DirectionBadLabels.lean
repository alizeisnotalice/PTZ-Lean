import R17.DirectionSpatialRows
import R17.GridNeighborhood

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z]

def forcedRow (ν:Z→I) (φ:Z→ℝ) (_n j:I):ℝ :=
  ∑z,φ z*pointMass (ν z) j

lemma forcedRow_stochastic (ν:Z→I) (φ:Z→ℝ) (hφ:∀z,0≤φ z) (hs:∑z,φ z=1):
    RowStochastic (forcedRow ν φ):=by
  constructor
  · intro n j
    exact sum_nonneg fun z _=>mul_nonneg (hφ z) (pointMass_nonneg _ _)
  · intro n
    unfold forcedRow
    rw [sum_comm]
    simp_rw [←mul_sum,pointMass_sum,mul_one,hs]

/-- At the forced first step, a label far from a good spatial centre
has exactly zero mass. This is an identity for the actual finite row. -/
theorem forcedRow_far_zero {τ:ℝ} (hτ:0<τ) (hsmall:τ≤1/40)
    (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ) (θq:X d)
    (hnear:∀z,φ z≠0→ ‖θ z-θq‖≤τ/16)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16) (n j:I)
    (hfar:1/4<‖lab j-θq‖):
    forcedRow ν φ n j=0 := by
  unfold forcedRow
  apply sum_eq_zero
  intro z _
  by_cases hz:φ z=0
  · simp [hz]
  · have hne:j≠ν z:=by
      intro hj
      have H:=norm_add_le (lab (ν z)-θ z) (θ z-θq)
      rw [sub_add_sub_cancel,←hj] at H
      linarith [hnear z hz,show ‖lab j-θ z‖≤τ/16 by rw [hj];exact hν z]
    simp [pointMass,hne]

/-- The source clipped replacement really makes all too-distant labels
impossible after a good step: retaining a label farther than 2τ from
any active preferred direction has probability exactly zero. -/
theorem replacementRow_far_zero {τ:ℝ} (hτ:0<τ) (hsmall:τ≤1/40)
    (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ) (θq:X d)
    (hnear:∀z,φ z≠0→ ‖θ z-θq‖≤τ/16)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16) (n j:I)
    (hfar:1/4<‖lab j-θq‖):
    replacementRow τ lab θ ν φ n j=0:=by
  unfold replacementRow
  apply sum_eq_zero
  intro z _
  by_cases hz:φ z=0
  · simp [hz]
  · have hne:j≠ν z:=by
      intro hj
      have H:=norm_add_le (lab (ν z)-θ z) (θ z-θq)
      rw [sub_add_sub_cancel,←hj] at H
      linarith [hnear z hz,show ‖lab j-θ z‖≤τ/16 by rw [hj];exact hν z]
    rw [show pointMass (ν z) j=0 by simp [pointMass,hne],mul_zero,add_zero]
    by_cases hn:j=n
    · have H:=norm_add_le (lab j-θ z) (θ z-θq)
      rw [sub_add_sub_cancel] at H
      have H':2*τ≤‖lab n-θ z‖:=by rw [←hn];linarith [hnear z hz]
      rw [replaceProbability_full hτ H',sub_self,zero_mul,mul_zero]
    · simp [pointMass,hn]

theorem marginal_far_zero_after_row {u:I→ℝ} {P:I→I→ℝ} (j:I) (h:∀n,P n j=0):
    rowPush u P j=0:=by unfold rowPush;simp [h]

/-- Supremum bound for true finite marginals on a good spatial region,
with the source angular charge. This is a quantified pointwise-to-sup
bridge, not an assumed essential-sup estimate. -/
theorem badLabel_sup_charge {Y:Type*} [Nonempty Y] (lab:I→X d) (θq:X d)
    (ζ:Y→I→ℝ) (hζ:∀x n,0≤ζ x n ∧ ζ x n≤1)
    {E τ:ℝ} (hE:0≤E) (hτ:0<τ)
    (hzero:E≤(τ/16)^2→∀x n,1/4<‖lab n-θq‖→ ζ x n=0):
    (∑n∈univ.filter (fun n=>1/4<‖lab n-θq‖),sSup (Set.range fun x=>ζ x n))≤
      (Fintype.card I:ℝ)*E/(τ/16)^2 := by
  have hb:∀n,sSup (Set.range fun x=>ζ x n)≤1:=fun n=>csSup_le (Set.range_nonempty _) (by
    rintro z ⟨x,rfl⟩
    exact (hζ x n).2)
  by_cases h:E≤(τ/16)^2
  · have H:∀n:I, n∈univ.filter (fun n=>1/4<‖lab n-θq‖)→sSup (Set.range fun x=>ζ x n)=0:=by
      intro n hn
      have he:(fun x=>ζ x n)=(fun _ :Y=>(0:ℝ)):=funext fun x=>hzero h x n (mem_filter.mp hn).2
      rw [he,Set.range_const,csSup_singleton]
    rw [sum_eq_zero (fun n hn=>H n hn)]
    positivity
  · have H: (∑n∈univ.filter (fun n=>1/4<‖lab n-θq‖),sSup (Set.range fun x=>ζ x n))≤(Fintype.card I:ℝ):=by
      refine (sum_le_sum (fun n _=>hb n)).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_univ _
    refine H.trans ?_
    apply (le_div_iff₀ (by positivity:(0:ℝ)<(τ/16)^2)).mpr
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg _)

end
end R17
