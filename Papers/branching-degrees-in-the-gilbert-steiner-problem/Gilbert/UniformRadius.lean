import Gilbert.JointUpperRate
noncomputable section
open Filter Set
open scoped Topology
namespace GS.JointRate
open GS.JointUpper
/-- Gaussian cap averaging bounds the normalized excess by a constant
uniform in every exponent 1/2<p<1, not merely in exponents near 1. -/
theorem power_budget : ∃ K:ℝ,0<K ∧ ∀ {d n:ℕ} {p:ℝ},0<d → 1/2<p → p<1 →
    n∈equalMassCounts d p → (n:ℝ)^(2*(1-p))≤1+K*(d:ℝ) := by
  let C:=capSecond 1/capMass 1;let B:=logTail 1;let K:=2+(1+C)*B*Real.exp B
  have C0:0≤C:=div_nonneg (capSecond_nonneg _) (capMass_pos _).le
  have B0:0≤B:=logTail_nonneg _
  have Kp:0<K:=by dsimp only [K];positivity
  refine ⟨K,Kp,?_⟩;intro d n p hd hp p1 mem
  have d1:(1:ℝ)≤d:=by exact_mod_cast hd
  have dp:(0:ℝ)<d:=by exact_mod_cast hd
  have ap:0<1-p:=sub_pos.mpr p1
  have H:=actual_finite_bound hd hp p1 mem (by norm_num:0<(1:ℝ))
  change _ ≤ 2/(d:ℝ)+(((d:ℝ)-1)+C)/(d:ℝ)*(B/(1:ℝ)^2)*Real.exp ((1-p)*B) at H
  rw [one_pow,div_one] at H
  have r:(((d:ℝ)-1)+C)/(d:ℝ)≤1+C:=by
    apply (div_le_iff₀ dp).mpr;nlinarith only [mul_nonneg (sub_nonneg.mpr d1) C0]
  have rp:0≤(((d:ℝ)-1)+C)/(d:ℝ):=div_nonneg (add_nonneg (sub_nonneg.mpr d1) C0) dp.le
  have e:Real.exp ((1-p)*B)≤Real.exp B:= Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (show 0≤p by linarith) B0])
  have m:=mul_le_mul (mul_le_mul_of_nonneg_right r B0) e (Real.exp_pos _).le (mul_nonneg (by positivity) B0)
  have two:2/(d:ℝ)≤2:=by apply (div_le_iff₀ dp).mpr;linarith
  have H':((n:ℝ)^(2*(1-p))-1)/((1-p)*(d:ℝ))≤K:= H.trans (add_le_add two m)
  have b:=(div_le_iff₀ (mul_pos ap dp)).mp H'
  have s:K*((1-p)*(d:ℝ))≤K*d:=by apply mul_le_mul_of_nonneg_left _ Kp.le;nlinarith only [mul_nonneg (show 0≤p by linarith) dp.le]
  linarith only [b,s]
/-- Away from p=1 the cost of all candidate degrees is polynomial, uniformly
even at the lower endpoint p↓1/2. -/
theorem away_linear_rate {η:ℝ}(ηp:0<η) : ∀ᶠ d:ℕ in atTop,∀ p:ℝ, 1/2<p → p<1 → η≤1-p →
    ∀ n∈equalMassCounts d p, Real.log (n:ℝ)/(d:ℝ)≤1/2 := by
  obtain ⟨K,Kp,Ku⟩:=power_budget
  let C:=Real.log (1+K)
  have tr:=tendsto_natCast_atTop_atTop (R:=ℝ)
  have inv:=tendsto_inv_atTop_zero.comp tr
  have logT:Tendsto (fun d:ℕ=>Real.log (d:ℝ)/(d:ℝ)) atTop (𝓝 0):=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tr
  have sm:Tendsto (fun d:ℕ => (C*(d:ℝ)⁻¹+Real.log (d:ℝ)/(d:ℝ))/(2*η)) atTop (𝓝 0):=by simpa using ((inv.const_mul C).add logT).div_const (2*η)
  filter_upwards [eventually_ge_atTop (1:ℕ),sm.eventually_le_const (by norm_num:0<(1/2:ℝ))] with d hd bound p hp p1 ap n nm
  obtain ⟨n2,_⟩:=equal_mass_reduction (show 0<p by linarith) nm
  have np:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have lg:0≤Real.log n:=Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have dp:(0:ℝ)<d:=by exact_mod_cast hd
  have d1:(1:ℝ)≤d:=by exact_mod_cast hd
  have raw: (n:ℝ)^(2*(1-p))≤(1+K)*(d:ℝ):=(Ku hd hp p1 nm).trans (by nlinarith only [d1])
  have b:=Real.log_le_log (Real.rpow_pos_of_pos np _) raw
  rw [Real.log_rpow np,Real.log_mul (by positivity) dp.ne'] at b
  have et:=mul_le_mul_of_nonneg_right ap lg
  have bb: 2*η*Real.log n≤C+Real.log (d:ℝ):=by dsimp only [C];linarith only [b,et]
  have den:0<2*η:=by positivity
  apply le_trans _ bound
  rw [le_div_iff₀ den,←div_eq_mul_inv,←add_div,div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right dp).mpr (by linarith only [bb])
end GS.JointRate
