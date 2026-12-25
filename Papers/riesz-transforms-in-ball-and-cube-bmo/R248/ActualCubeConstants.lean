import R248.ActualCubeWholeTime

/-! Pure explicit uniform constants: the logarithmic square root does not
hide dependence on d. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem intervalHardyConstant_ne_top:intervalHardyConstant≠∞:=by
  unfold intervalHardyConstant
  finiteness

def cubeTimeCoeff:ℝ:=((1/2:ℝ≥0∞)+intervalHardyConstant).toReal

theorem cubeTimeCoeff_nonneg:0≤cubeTimeCoeff:=ENNReal.toReal_nonneg

theorem cubeTimeCoeff_eq:ENNReal.ofReal cubeTimeCoeff=(1/2:ℝ≥0∞)+intervalHardyConstant:=by
  unfold cubeTimeCoeff
  rw [ENNReal.ofReal_toReal]
  exact ENNReal.add_ne_top.mpr ⟨by norm_num,intervalHardyConstant_ne_top⟩

def cubeExteriorUniversal:ℝ:=
    (Real.sqrt Real.pi)⁻¹*((4*48^3+4)/Real.sqrt (Real.log 3)+Real.sqrt 3*Real.sqrt cubeTimeCoeff)

theorem cubeExteriorUniversal_nonneg:0≤cubeExteriorUniversal:=by
  unfold cubeExteriorUniversal
  positivity

theorem cubeExteriorUniversal_bound {d:ℕ} (hd:0<d):
    ENNReal.ofReal (Real.sqrt Real.pi)⁻¹*cubeWholeTimeBound d≤
       ENNReal.ofReal (cubeExteriorUniversal*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  have hD:1≤(d:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hd
  have hL:0≤Real.log ((d:ℝ)^3):=Real.log_nonneg (one_le_pow₀ hD)
  have hLog:Real.log ((d:ℝ)^3)≤3*Real.log ((d:ℝ)+2):=by
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hD) (by linarith)) (by norm_num)
  have hS:Real.sqrt (Real.log ((d:ℝ)^3))≤Real.sqrt 3*Real.sqrt (Real.log ((d:ℝ)+2)):=by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
    exact Real.sqrt_le_sqrt hLog
  have h3:0<Real.log 3:=Real.log_pos (by norm_num)
  have hB:Real.sqrt (Real.log 3)≤Real.sqrt (Real.log ((d:ℝ)+2)):=
    Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
  have hK:0≤(4*48^3+4:ℝ)/Real.sqrt (Real.log 3):=by positivity
  have hC:(4*48^3+4:ℝ)≤((4*48^3+4)/Real.sqrt (Real.log 3))*Real.sqrt (Real.log ((d:ℝ)+2)):=by
    calc
      _=((4*48^3+4)/Real.sqrt (Real.log 3))*Real.sqrt (Real.log 3):=by field_simp [(Real.sqrt_pos.2 h3).ne']
      _≤_:=mul_le_mul_of_nonneg_left hB hK
  have hF:∀ u:ℝ,0≤u→(ENNReal.ofReal u)^((1:ℝ)/2)=ENNReal.ofReal (Real.sqrt u):=by
    intro u hu
    rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg hu (by norm_num)]
  unfold cubeWholeTimeBound cubeExteriorUniversal
  rw [←cubeTimeCoeff_eq,hF _ hL,hF _ cubeTimeCoeff_nonneg,
    ←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_add (by norm_num) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by norm_num),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _=(4*48^3+4)+Real.sqrt (Real.log ((d:ℝ)^3))*Real.sqrt cubeTimeCoeff:=by ring
    _≤((4*48^3+4)/Real.sqrt (Real.log 3))*Real.sqrt (Real.log ((d:ℝ)+2))+
         (Real.sqrt 3*Real.sqrt (Real.log ((d:ℝ)+2)))*Real.sqrt cubeTimeCoeff:=
      add_le_add hC (mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _))
    _=_:=by ring

theorem cube_near_ratio_bound {d:ℕ} (hd:0<d):
    (1+1/(d:ℝ))^d≤Real.exp 1:=by
  have hD:0<(d:ℝ):=Nat.cast_pos.2 hd
  calc
    _≤(Real.exp (1/(d:ℝ)))^d:=pow_le_pow_left₀ (by positivity) (by rw [add_comm];exact Real.add_one_le_exp _) d
    _=Real.exp 1:=by
      rw [←Real.exp_nat_mul]
      congr 1
      field_simp [hD.ne']

def cubeUpperUniversal:ℝ:=Real.sqrt (Real.exp 1)/Real.sqrt (Real.log 3)+2*cubeExteriorUniversal

theorem cube_near_plus_exterior_bound {d:ℕ} (hd:0<d):
    Real.sqrt (Real.exp 1)+2*cubeExteriorUniversal*Real.sqrt (Real.log ((d:ℝ)+2))≤
       cubeUpperUniversal*Real.sqrt (Real.log ((d:ℝ)+2)):=by
  have hD:1≤(d:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hd
  have h3:0<Real.log 3:=Real.log_pos (by norm_num)
  have hS:Real.sqrt (Real.log 3)≤Real.sqrt (Real.log ((d:ℝ)+2)):=
    Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
  have H:Real.sqrt (Real.exp 1)≤Real.sqrt (Real.exp 1)/Real.sqrt (Real.log 3)*Real.sqrt (Real.log ((d:ℝ)+2)):=by
    calc
      _=Real.sqrt (Real.exp 1)/Real.sqrt (Real.log 3)*Real.sqrt (Real.log 3):=by field_simp [(Real.sqrt_pos.2 h3).ne']
      _≤_:=mul_le_mul_of_nonneg_left hS (by positivity)
  unfold cubeUpperUniversal
  linarith

end
end R248.Actual
