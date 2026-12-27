import Caloric.ActualJWStoppingArithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Source-only quantitative final selection in Jones--Wolff pp138–143.
Choose M first for heavy-square cost; then dyadic depth N large enough
for M²≤log(1/ρ), Type-I power content, Type-II log ratio and maximal
mesh. Constants depend only on the earlier fixed epsilon/B and not N.
No asserted local analytic mass comparison. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Filter Real Set

def jwMesh (N:ℕ):ℝ:=(1/2:ℝ)^N

theorem jwMesh_pos(N:ℕ):0<jwMesh N:=pow_pos (by norm_num) _
theorem jwMesh_lt_one {N:ℕ}(hN:0<N):jwMesh N<1:=by
  unfold jwMesh
  exact pow_lt_one₀ (by norm_num) (by norm_num) hN.ne'
theorem jwMesh_tendsto:Tendsto jwMesh atTop (𝓝 0):=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem jwLogMesh_eq (N:ℕ):Real.log (1/jwMesh N)=(N:ℝ)*Real.log 2:=by
  rw [jwMesh,one_div,Real.log_inv,Real.log_pow,
    one_div,Real.log_inv]
  ring

theorem jwLogMesh_tendsto:Tendsto (fun N:ℕ=>Real.log (1/jwMesh N)) atTop atTop:=by
  refine (Filter.Tendsto.const_mul_atTop (Real.log_pos (by norm_num:1<(2:ℝ)))
    (tendsto_natCast_atTop_atTop (R:=ℝ))).congr ?_
  intro N
  rw [jwLogMesh_eq,mul_comm]

theorem jwMesh_power_tendsto {e:ℝ}(he:0<e):
    Tendsto (fun N:ℕ=>(jwMesh N)^e) atTop (𝓝 0):=by
  have h:= (Real.continuous_rpow_const he.le).continuousAt.tendsto.comp jwMesh_tendsto
  simpa only [Function.comp_def,Real.zero_rpow he.ne'] using h

theorem jwMesh_logratio_tendsto:
    Tendsto (fun N:ℕ=>Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N)) atTop (𝓝 0):=by
  have h:Tendsto (fun x:ℝ=>Real.log x/x) atTop (𝓝 0):=by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h.comp jwLogMesh_tendsto

/-- Uniform simultaneous smallness. C includes the fixed finite color
count, content constants and flux estimates after choosing B. -/
theorem jw_global_parameters {e C B δ:ℝ}(he:0<e)(hC:0≤C)(hB:0≤B)(hδ:0<δ) :
    ∃M N:ℕ,0<M∧0<N∧(M:ℝ)^2≤Real.log (1/jwMesh N)∧
      1<Real.log (1/jwMesh N)∧
      jwMesh N<δ∧
      C*B/(M:ℝ)+C*(jwMesh N)^(e/2)<δ∧
      C*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e<δ:=by
  obtain ⟨M,hM⟩:=exists_nat_gt (max 1 (C*B/(δ/2)))
  have hM1:(1:ℝ)<M:=(le_max_left _ _).trans_lt hM
  have hMp:0<(M:ℝ):=by linarith
  have hMnat:0<M:=by exact_mod_cast hMp
  have hHeavy:C*B/(M:ℝ)<δ/2:=by
    apply (div_lt_iff₀ hMp).2
    have hh:= (le_max_right 1 (C*B/(δ/2))).trans_lt hM
    have heq:0<δ/2:=by positivity
    have hH: C*B<(M:ℝ)*(δ/2):=(div_lt_iff₀ heq).1 hh
    nlinarith only [hH]
  have hTypeI:Tendsto (fun N:ℕ=>C*(jwMesh N)^(e/2)) atTop (𝓝 0):=by
    simpa using (jwMesh_power_tendsto (by positivity:0<e/2)).const_mul C
  have hTypeII:Tendsto (fun N:ℕ=>C*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e)
      atTop (𝓝 0):=by
    simpa using (jwMesh_logratio_tendsto.const_mul C).div_const e
  have h1 := jwLogMesh_tendsto.eventually_ge_atTop ((M:ℝ)^2)
  have h2 := jwLogMesh_tendsto.eventually_gt_atTop 1
  have h3 := jwMesh_tendsto.eventually_lt_const hδ
  have h4 := hTypeI.eventually_lt_const (by positivity:0<δ/2)
  have h5 := hTypeII.eventually_lt_const hδ
  obtain ⟨N,hN,hm,hl,hr,hI,hII⟩:=
    ((eventually_ge_atTop (1:ℕ)).and (h1.and (h2.and (h3.and (h4.and h5))))).exists
  exact ⟨M,N,hMnat,by omega,hm,hl,hr,by linarith,hII⟩

end Caloric.Actual
