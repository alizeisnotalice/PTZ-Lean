import Caloric.ActualSelectionGauge
import Caloric.ActualContractionBudget

/-! The genuine source exponent and polynomial loss. Index j here is
zero based (paper level j+1). The exact power relation
λ_{j+1}^{(s−2)θ}=(1−γ)^j cancels the exponential stage energy.
The remaining factor is at most (j+1)^−6, as in eq:boxes. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Real Filter
set_option maxHeartbeats 1000000

def selectionExponent (M:ℕ)(θ γ:ℝ):ℝ:=2-log (1-γ)/((M:ℝ)*θ*log 2)
def selectionLogPower (θ:ℝ):ℝ:=16+6/θ

theorem selectionExponent_gt_two {M:ℕ}(hM:0<M){θ γ:ℝ}(hθ:0<θ)(hγ:0<γ)(hγ1:γ<1):
    2<selectionExponent M θ γ:=by
  unfold selectionExponent
  have hL:log (1-γ)<0:=log_neg (by linarith) (by linarith)
  have hD:0<(M:ℝ)*θ*log 2:=mul_pos (mul_pos (by exact_mod_cast hM) hθ) (log_pos (by norm_num))
  linarith [div_neg_of_neg_of_pos hL hD]

theorem selectionExponent_rate {M:ℕ}(hM:0<M){θ γ:ℝ}(hθ:0<θ)(hγ:0<γ)(hγ1:γ<1):
    (contractRho M)^((selectionExponent M θ γ-2)*θ)=1-γ:=by
  have hρ:0<contractRho M:=by unfold contractRho;positivity
  have hLog:log (contractRho M)=-(M:ℝ)*log 2:=by
    unfold contractRho
    rw [Real.log_pow,Real.log_inv]
    ring
  have hD:((M:ℝ)*θ*log 2)≠0:=by positivity
  rw [Real.rpow_def_of_pos hρ,hLog]
  have hE: -((M:ℝ))*log 2*((selectionExponent M θ γ-2)*θ)=log (1-γ):=by
    unfold selectionExponent
    field_simp [hD,hθ.ne',show (M:ℝ)≠0 by positivity,(log_pos (by norm_num:1<(2:ℝ))).ne']
    ring
  rw [hE,exp_log (by linarith)]

theorem actual_selection_scalar_decay {ρ θ s c:ℝ}
    (hρ:0<ρ)(hρ1:ρ<1)(hθ:0<θ)(hs:2<s)(hc:0<c)(hc1:c≤1)
    (hRate:ρ^((s-2)*θ)=c)(j:ℕ):
    ((selectionRadius ρ j)/(ρ^j))^θ*(selectionRadius ρ j)^(2*θ)*
      c^(j+1)/((((j+1:ℕ):ℝ)^(selectionLogPower θ)*(selectionRadius ρ j)^s)^θ)
      ≤ ((j+1:ℕ):ℝ)^(-6:ℝ) := by
  let J:ℝ:=((j+1:ℕ):ℝ)
  let L:=ρ^j
  let R:=selectionRadius ρ j
  let A:=selectionLogPower θ
  have hJ:1≤J:=by unfold J;exact_mod_cast (show 1≤j+1 by omega)
  have hJ0:0<J:=by linarith
  have hL:0<L:=pow_pos hρ _
  have hR:0<R:=selectionRadius_pos hρ j
  have hE:R=J^16*L:=by rfl
  have hLenPow:L^((s-2)*θ)=c^j:=by
    unfold L
    rw [←Real.rpow_natCast,←Real.rpow_mul hρ.le,mul_comm,
      Real.rpow_mul hρ.le,hRate,Real.rpow_natCast]
  have h1:R/L=J^16:=by rw [hE,mul_div_cancel_right₀ _ hL.ne']
  have hA:A*θ=16*θ+6:=by unfold A selectionLogPower;field_simp [hθ.ne']
  change (R/L)^θ*R^(2*θ)*c^(j+1)/( (J^A*R^s)^θ)≤J^(-6:ℝ)
  rw [h1,Real.mul_rpow (by positivity) (by positivity:0≤R^s),
    ←Real.rpow_mul hJ0.le,←Real.rpow_mul hR.le,←Real.rpow_natCast,
    ←Real.rpow_mul hJ0.le,hA,pow_succ,←hLenPow]
  have hApos:0<J^(16*θ+6):=Real.rpow_pos_of_pos hJ0 _
  have hSpos:0<R^(s*θ):=Real.rpow_pos_of_pos hR _
  have hAeq:J^(16*θ+6)=J^(16*θ)*J^(6:ℝ):=Real.rpow_add hJ0 _ _
  have hBeq:R^(s*θ)=R^(2*θ)*R^((s-2)*θ):=by
    rw [←Real.rpow_add hR];congr 1;ring
  have hJpow:R^((s-2)*θ)=(J^16)^((s-2)*θ)*L^((s-2)*θ):=by
    rw [hE,Real.mul_rpow (by positivity) hL.le]
  rw [hAeq,hBeq,hJpow]
  have hLower:1≤(J^16)^((s-2)*θ):=
    Real.one_le_rpow (one_le_pow₀ hJ) (mul_nonneg (by linarith) hθ.le)
  have hRpow:0<R^(2*θ):=Real.rpow_pos_of_pos hR _
  have hJp:0<J^(16*θ):=Real.rpow_pos_of_pos hJ0 _
  have hLp:0<L^((s-2)*θ):=Real.rpow_pos_of_pos hL _
  have h6:0<J^(6:ℝ):=Real.rpow_pos_of_pos hJ0 _
  have hInv:J^(-6:ℝ)*J^(6:ℝ)=1:=by rw [←Real.rpow_add hJ0];norm_num
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _≤ J^(16*θ)*R^(2*θ)*L^((s-2)*θ):=by
      norm_num only [Nat.cast_ofNat]
      rw [←mul_assoc]
      exact mul_le_of_le_one_right (by positivity : 0≤J^(16*θ)*R^(2*θ)*L^((s-2)*θ)) hc1
    _≤ J^(16*θ)*R^(2*θ)*L^((s-2)*θ)*(J^16)^((s-2)*θ):=
      le_mul_of_one_le_right (by positivity) hLower
    _=J^(-6:ℝ)*(J^(16*θ)*J^(6:ℝ)*(R^(2*θ)*((J^16)^((s-2)*θ)*L^((s-2)*θ)))):=by
      calc
        _=J^(16*θ)*R^(2*θ)*L^((s-2)*θ)*(J^16)^((s-2)*θ)*(J^(-6:ℝ)*J^(6:ℝ)):=by rw [hInv,mul_one]
        _=_:=by ring

theorem actual_selection_scalar_decay_source {M:ℕ}(hM:0<M){θ γ:ℝ}
    (hθ:0<θ)(hγ:0<γ)(hγ1:γ<1)(j:ℕ):
    ((selectionRadius (contractRho M) j)/((contractRho M)^j))^θ*
      (selectionRadius (contractRho M) j)^(2*θ)*(1-γ)^(j+1)/
      ((((j+1:ℕ):ℝ)^(selectionLogPower θ)*
       (selectionRadius (contractRho M) j)^(selectionExponent M θ γ))^θ)
       ≤((j+1:ℕ):ℝ)^(-6:ℝ):=by
  have hρ:0<contractRho M:=by unfold contractRho;positivity
  have hρ1:contractRho M<1:=by
    unfold contractRho
    exact pow_lt_one₀ (by norm_num) (by norm_num) hM.ne'
  exact actual_selection_scalar_decay hρ hρ1 hθ
    (selectionExponent_gt_two hM hθ hγ hγ1) (by linarith) (by linarith)
    (selectionExponent_rate hM hθ hγ hγ1) j

end Caloric.Actual
