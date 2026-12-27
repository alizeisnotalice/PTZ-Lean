import Caloric.ActualJWEventualStage
import Caloric.ActualJWCapacityScaledContent

/-! Actual scalar slack choices needed in the literal JW type-I
and II stages. The fixed constants in the Green-gradient and
capacity estimates are absorbed by going to a finer genuine
dyadic mesh, never by claiming their constants equal one.
Source-only. -/
noncomputable section
open scoped NNReal ENNReal Topology
namespace Caloric.Actual
open Filter Real

theorem jw_stage_exponents {s:ℝ}(hs:1<s):
    ∃δ:ℝ,0<δ∧δ≤1/8∧(1+2*δ)*(1+δ)≤s∧1+δ≤s:=by
  let δ:ℝ:=min ((s-1)/8) (1/8)
  have hp:0<δ:=lt_min (by linarith) (by norm_num)
  have h8:δ≤1/8:=min_le_right _ _
  have hS:δ≤(s-1)/8:=min_le_left _ _
  have hδ2:δ^2≤δ/8:=by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h8)]
  exact ⟨δ,hp,h8,by nlinarith,by linarith⟩

theorem jw_fixed_gradient_factor_eventually {δ C:ℝ}(hδ:0<δ)(hC:0≤C):
    ∀ᶠN:ℕ in atTop,C*(jwMesh N)^(δ/2)≤(jwMesh N)^(δ/4):=by
  have hT:Tendsto (fun N:ℕ=>C*(jwMesh N)^(δ/4)) atTop (𝓝 0):=by
    simpa using (jwMesh_power_tendsto (by positivity:0<δ/4)).const_mul C
  filter_upwards [hT.eventually_le_const (by norm_num:0<(1:ℝ))] with N hN
  have hPow:(jwMesh N)^(δ/2)=(jwMesh N)^(δ/4)*(jwMesh N)^(δ/4):=by
    rw [←Real.rpow_add (jwMesh_pos N)]
    congr 1
    ring
  rw [hPow,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg (jwMesh_pos N).le _)).trans_eq (one_mul _)

theorem jw_typeII_log_with_factor {δ C:ℝ}(hδ:0<δ)(hC:0≤C):
    ∀ᶠN:ℕ in atTop,∀g:ℝ,0<g→g≤C*(jwMesh N)^(δ/2)→
      (δ/4)*Real.log (1/jwMesh N)≤Real.log (1/g):=by
  filter_upwards [jw_fixed_gradient_factor_eventually hδ hC,eventually_ge_atTop 1] with N hFac hN
  intro g hg hG
  have hgg:g≤(jwMesh N)^((δ/2)/2):=by
    rw [show δ/2/2=δ/4 by ring]
    exact hG.trans hFac
  have H:=jw_typeII_log_lower (ρ:=jwMesh N) (ε:=δ/2)
    (jwMesh_pos N) (jwMesh_lt_one (by omega)) (by positivity) hg hgg
  simpa only [show δ/2/2=δ/4 by ring] using H

/-- A literal log-log upper budget for normalized positive entropy
from the uniform O(M² log(1/ρ)) gradient bound and the prescribed
M²≤log(1/ρ). -/
theorem jw_stage_log_gradient_bound {M L C:ℝ}(hM:0<M)(hL:Real.exp 1≤L)
    (hC:1≤C)(hM2:M^2≤L):
    Real.log (C*M^2*L)≤(Real.log C+2)*Real.log L:=by
  have hL1:1<L:=lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hL
  have hLo:1≤Real.log L:=by
    have H:=Real.log_le_log (Real.exp_pos 1) hL
    rwa [Real.log_exp] at H
  have hC0:0<C:=zero_lt_one.trans_le hC
  have hL0:0<L:=zero_lt_one.trans hL1
  have hMC:0<M^2:=sq_pos_of_pos hM
  have hLogM:=Real.log_le_log hMC hM2
  rw [Real.log_mul (mul_pos hC0 hMC).ne' hL0.ne',Real.log_mul hC0.ne' hMC.ne']
  nlinarith [mul_nonneg (Real.log_nonneg hC) (sub_nonneg.mpr hLo)]

end Caloric.Actual
