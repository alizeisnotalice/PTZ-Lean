import Gilbert.JointUpperRate
noncomputable section
open Filter Set
open scoped Topology
namespace GS.JointRate
/-- Taking logarithms of the joint equivalent entails a removable 0/0
at c=0. Both endpoint inequalities are proved by logarithm inequalities. -/
theorem log_corollary {d n:ℕ→ℕ} {p:ℕ→ℝ} (hd:Tendsto d atTop atTop)
    (hp:∀ j,p j<1)(hn:∀ᶠ j in atTop,0<n j)
    (main:Tendsto (fun j=>((n j:ℝ)^(2*(1-p j))-1)/((1-p j)*(d j:ℝ))) atTop (𝓝 1))
    {c:ℝ}(c0:0≤c)(adc:Tendsto (fun j=>(1-p j)*(d j:ℝ)) atTop (𝓝 c)):
    Tendsto (fun j=>Real.log (n j)/(d j:ℝ)) atTop (𝓝 (if c=0 then 1/2 else Real.log (1+c)/(2*c))) := by
  let X:=fun j=>(n j:ℝ)^(2*(1-p j))-1
  let w:=fun j=>(1-p j)*(d j:ℝ)
  let v:=fun j=>X j/w j
  have vt:Tendsto v atTop (𝓝 1):=main
  have wt:Tendsto w atTop (𝓝 c):=adc
  have positive:∀ᶠ j in atTop, 0<w j ∧ 0<(n j:ℝ) ∧ 0≤X j:=by
    filter_upwards [hd.eventually (eventually_ge_atTop (1:ℕ)),hn] with j dj nj
    have np:(1:ℝ)≤n j:=by exact_mod_cast nj
    have ap:=sub_pos.mpr (hp j)
    exact ⟨mul_pos ap (by exact_mod_cast dj),by exact_mod_cast nj,sub_nonneg.mpr (Real.one_le_rpow np (by positivity))⟩
  have xt:Tendsto X atTop (𝓝 c):=by
    apply (show Tendsto (fun j=>v j*w j) atTop (𝓝 c) by simpa using vt.mul wt).congr'
    filter_upwards [positive] with j pos;exact div_mul_cancel₀ _ pos.1.ne'
  have relation:∀ᶠ j in atTop,Real.log (n j)/(d j:ℝ)=Real.log (1+X j)/(2*w j):=by
    filter_upwards [positive] with j pos
    have eq:1+X j=(n j:ℝ)^(2*(1-p j)):=by dsimp [X];ring
    rw [eq,Real.log_rpow pos.2.1]
    change Real.log (n j)/(d j:ℝ)=2*(1-p j)*Real.log (n j)/(2*((1-p j)*(d j:ℝ)))
    have ja:(1-p j)≠0:=sub_ne_zero.mpr (hp j).ne'
    by_cases zero:(d j:ℝ)=0
    · simp [zero]
    · field_simp [zero,ja] <;> ring
  by_cases h:c=0
  · subst c;simp only [if_pos rfl]
    have u:Tendsto (fun j=>v j/2) atTop (𝓝 (1/2)):=vt.div_const _
    have l:Tendsto (fun j=>v j/(X j+2)) atTop (𝓝 (1/2)):=by
      simpa using vt.div (xt.add_const 2) (by norm_num:(0:ℝ)+2≠0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    · filter_upwards [positive,relation] with j P eq
      rw [eq]
      have H:=Real.le_log_one_add_of_nonneg P.2.2
      have den:0<X j+2:=by linarith [P.2.2]
      apply (le_div_iff₀ (mul_pos (by norm_num) P.1)).mpr
      apply le_trans _ H
      apply le_of_eq;change (X j/w j)/(X j+2)*(2*w j)=2*X j/(X j+2)
      field_simp [P.1.ne',den.ne'] <;> ring
    · filter_upwards [positive,relation] with j P eq
      rw [eq]
      have H:=Real.log_le_sub_one_of_pos (show 0<1+X j by linarith [P.2.2])
      have H':Real.log (1+X j)≤X j:=by linarith
      dsimp [v];rw [div_div, mul_comm (w j) (2:ℝ)]
      exact div_le_div_of_nonneg_right H' (mul_nonneg (by norm_num) P.1.le)
  · rw [if_neg h]
    have lp:0<1+c:=by linarith
    have ex:Tendsto (fun j=>Real.log (1+X j)/(2*w j)) atTop (𝓝 (Real.log (1+c)/(2*c))):=
      (((Real.continuousAt_log lp.ne').tendsto).comp ((tendsto_const_nhds (x:=1)).add xt)).div (wt.const_mul 2) (mul_ne_zero (by norm_num) h)
    exact ex.congr' (relation.mono fun _ eq=>eq.symm)
end GS.JointRate
