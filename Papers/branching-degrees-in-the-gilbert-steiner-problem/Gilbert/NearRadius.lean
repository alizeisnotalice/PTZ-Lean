import Gilbert.UniformRadius
noncomputable section
open Filter Set
open scoped Topology
namespace GS.JointRate
open GS.JointUpper
/-- Uniform sharp upper for all attainable equal-mass counts when maximizing
over the entire open interval of exponents. -/
theorem uniform_log_upper {ε:ℝ}(εp:0<ε):∀ᶠ d:ℕ in atTop,∀ p:ℝ,1/2<p → p<1 →
    ∀ n∈equalMassCounts d p,Real.log (n:ℝ)/(d:ℝ)≤1/2+ε := by
  obtain ⟨t,t1,ub⟩:=logTail_ratio εp
  let C:=capSecond t/capMass t-1;let B:=logTail t/t^2;let L:=logTail t
  have B0:0≤B:=div_nonneg (logTail_nonneg _) (sq_nonneg _)
  have L0:0≤L:=logTail_nonneg _
  have tp:0<t:=by linarith
  have hi:Tendsto (fun q:ℕ=>(q:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ei:Tendsto (fun q:ℕ=>B*Real.exp ((q:ℝ)⁻¹*L)) atTop (𝓝 B):=by
    simpa using (((Real.continuous_exp.tendsto 0).comp (by simpa using hi.mul_const L)).const_mul B)
  have EB:=ei.eventually_lt_const (show B<1+2*ε by change logTail t/t^2<_ ;linarith only [ub,εp])
  obtain ⟨q,hq,Eq⟩:=(EB.and (eventually_ge_atTop (1:ℕ))).exists
  let η:=(q:ℝ)⁻¹
  have ηp:0<η:=inv_pos.mpr (by exact_mod_cast Eq)
  let E:=Real.exp (η*L)
  have large:Tendsto (fun d:ℕ=>2*(d:ℝ)⁻¹+(1+C*(d:ℝ)⁻¹)*B*E) atTop (𝓝 (B*E)):=by
    simpa using (hi.const_mul 2).add ((((tendsto_const_nhds (x:=1)).add (hi.const_mul C)).mul_const B).mul_const E)
  have largest:=large.eventually_le_const hq
  filter_upwards [away_linear_rate ηp,largest,eventually_ge_atTop (1:ℕ)] with d away limit hd p hp p1 n nm
  by_cases low:η≤1-p
  · exact (away p hp p1 low n nm).trans (by linarith)
  have ap:0<1-p:=sub_pos.mpr p1
  have dp:(0:ℝ)<d:=by exact_mod_cast hd
  have d1:(1:ℝ)≤d:=by exact_mod_cast hd
  have H:=actual_finite_bound hd hp p1 nm tp
  have AN:0≤((d:ℝ)-1)+capSecond t/capMass t:=
    add_nonneg (sub_nonneg.mpr d1) (div_nonneg (capSecond_nonneg _) (capMass_pos _).le)
  have Z:(((d:ℝ)-1)+capSecond t/capMass t)/(d:ℝ)=1+C*(d:ℝ)⁻¹:=by dsimp only [C];field_simp;ring
  rw [Z,div_eq_mul_inv (2:ℝ) (d:ℝ)] at H
  have E0:Real.exp ((1-p)*logTail t)≤E:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge low)) L0)
  have s:(1+C*(d:ℝ)⁻¹)*B≥0:=mul_nonneg (by rw [←Z];exact div_nonneg AN dp.le) B0
  have HH:=H.trans ((add_le_add_left (mul_le_mul_of_nonneg_left E0 s) _).trans limit)
  obtain ⟨n2,_⟩:=equal_mass_reduction (show 0<p by linarith) nm
  have np:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have lg:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos np (2*(1-p)))
  rw [Real.log_rpow np] at lg
  have G:= (div_le_iff₀ (mul_pos ap dp)).mp HH
  apply (div_le_iff₀ dp).mpr
  apply (mul_le_mul_left (show 0<2*(1-p) by positivity)).mp
  linarith only [lg,G]
end GS.JointRate
