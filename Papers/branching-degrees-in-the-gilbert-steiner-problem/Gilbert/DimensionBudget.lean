import Gilbert.FrameLift
import Gilbert.NumberChoice
noncomputable section
open Filter
open scoped Topology
namespace GS.Multiscale
/-- Polynomially many pairs still admit coherence q^(-1/4), uniformly in
the total column count below C q^h. -/
theorem dimension_budget (h C:ℝ)(Cp:0<C) : ∀ᶠ q:ℕ in atTop,∀ N:ℝ,0≤N → N≤C*(q:ℝ)^h →
    4*N^2*Real.exp (-(q:ℝ)*((q:ℝ)^(-(1/4:ℝ)))^2/18)+N*Real.exp (-2*(q:ℝ))<1 := by
  have qT:=tendsto_natCast_atTop_atTop (R:=ℝ)
  have st: Tendsto (fun q:ℕ=>(q:ℝ)^(1/2:ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num:0<(1/2:ℝ))).comp qT
  have first := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4*h) (1/18) (by norm_num)).comp st
  have second := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero h 2 (by norm_num)).comp qT
  have tend : Tendsto (fun q:ℕ =>4*C^2*(((q:ℝ)^(1/2:ℝ))^(4*h)*Real.exp (-(1/18)*(q:ℝ)^(1/2:ℝ)))+
      C*((q:ℝ)^h*Real.exp (-2*(q:ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (first.const_mul (4*C^2)).add (second.const_mul C)
  filter_upwards [eventually_ge_atTop (1:ℕ),tend.eventually_lt_const (by norm_num:(0:ℝ)<1)] with q hq hB N N0 Nu
  have qp:(0:ℝ)<q:=by exact_mod_cast hq
  have hpow: ((q:ℝ)^(1/2:ℝ))^(4*h)=((q:ℝ)^h)^2:=by
    rw [←Real.rpow_mul qp.le,←Real.rpow_mul_natCast qp.le]; norm_num;congr 1 <;> ring
  have prod:(q:ℝ)*((q:ℝ)^(-(1/4:ℝ)))^2=(q:ℝ)^(1/2:ℝ):=by
    rw [mul_comm,←Real.rpow_mul_natCast qp.le,←Real.rpow_add_one qp.ne'];norm_num
  rw [hpow] at hB
  have e: -(q:ℝ)*((q:ℝ)^(-(1/4:ℝ)))^2/18= -(1/18)*(q:ℝ)^(1/2:ℝ):=by rw [←prod];ring
  rw [e]; apply lt_of_le_of_lt _ hB
  have A:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ N0 Nu 2) (by positivity:0≤4*Real.exp (-(1/18)*(q:ℝ)^(1/2:ℝ)))
  have B:=mul_le_mul_of_nonneg_right Nu (Real.exp_pos (-2*(q:ℝ))).le
  rw [mul_pow] at A;linarith only [A,B]
end GS.Multiscale
